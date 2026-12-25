/-
Copyright (c) 2023 Scott Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Morrison
-/
import REPL.JSON
import REPL.Frontend
import REPL.Util.Path
import REPL.Lean.ContextInfo
import REPL.Lean.Environment
import REPL.Lean.InfoTree
import REPL.Lean.InfoTree.ToJson
import REPL.Snapshots
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.InitAttr
import Lean.Structure

/-!
# A REPL for Lean.

Communicates via JSON on stdin and stdout. Commands should be separated by blank lines.

Commands may be of the form
```
{ "cmd" : "import Mathlib.Data.List.Basic\ndef f := 2" }
```
or
```
{ "cmd" : "example : f = 2 := rfl", "env" : 3 }
```

The `env` field, if present,
must contain a number received in the `env` field of a previous response,
and causes the command to be run in the existing environment.

If there is no `env` field, a new environment is created.

You can only use `import` commands when you do not specify the `env` field.

You can backtrack simply by using earlier values for `env`.

The results are of the form
```
{"sorries":
 [{"pos": {"line": 1, "column": 18},
   "endPos": {"line": 1, "column": 23},
   "goal": "\n⊢ Nat"}],
 "messages":
 [{"severity": "error",
   "pos": {"line": 1, "column": 23},
   "endPos": {"line": 1, "column": 26},
   "data":
   "type mismatch\n  rfl\nhas type\n  f = f : Prop\nbut is expected to have type\n  f = 2 : Prop"}],
 "env": 6}
 ```
 showing any messages generated, or sorries with their goal states.
 Information is generated for tactic mode sorries, but not for term mode sorries.
-/

open Lean Elab

namespace REPL

/-- The monadic state for the Lean REPL. -/
structure State where
  /--
  Environment snapshots after complete declarations.
  The user can run a declaration in a given environment using `{"cmd": "def f := 37", "env": 17}`.
  -/
  cmdStates : Array CommandSnapshot := #[]
  /--
  Proof states after individual tactics.
  The user can run a tactic in a given proof state using `{"tactic": "exact 42", "proofState": 5}`.
  Declarations with containing `sorry` record a proof state at each sorry,
  and report the numerical index for the recorded state at each sorry.
  -/
  proofStates : Array ProofSnapshot := #[]
  /--
  Per-environment cache of constants already proven `sorryAx`-free by
  `findKernelSorryFallback`, kept parallel to `cmdStates`.
  -/
  sorryFreeCaches : Array Lean.NameSet := #[]

/--
The Lean REPL monad.

We only use this with `m := IO`, but it is set up as a monad transformer for flexibility.
-/
abbrev M (m : Type → Type) := StateT State m

variable [Monad m] [MonadLiftT IO m]

/-- Record an `CommandSnapshot` into the REPL state, returning its index for future use. -/
def recordCommandSnapshot (state : CommandSnapshot) (sorryFreeCache : Lean.NameSet := {}) : M m Nat := do
  let id := (← get).cmdStates.size
  modify fun s => { s with
    cmdStates := s.cmdStates.push state
    sorryFreeCaches := s.sorryFreeCaches.push sorryFreeCache }
  return id

/-- Record a `ProofSnapshot` into the REPL state, returning its index for future use. -/
def recordProofSnapshot (proofState : ProofSnapshot) : M m Nat := do
  let id := (← get).proofStates.size
  modify fun s => { s with proofStates := s.proofStates.push proofState }
  return id

def sorries (trees : List InfoTree) (env? : Option Environment) (rootGoals? : Option (List MVarId))
: M m (List Sorry) :=
  trees.flatMap InfoTree.sorries |>.filter (fun t => match t.2.1 with
    | .term _ none => false
    | _ => true ) |>.mapM
      fun ⟨ctx, g, pos, endPos⟩ => do
        let (goal, proofState) ← match g with
        | .tactic g => do
          let lctx ← ctx.runMetaM {} do
              match ctx.mctx.findDecl? g with
              | some decl => return decl.lctx
              | none => throwError "unknown metavariable '{g}'"
          let s ← ProofSnapshot.create ctx lctx env? [g] rootGoals?
          pure ("\n".intercalate <| (← s.ppGoals).map fun s => s!"{s}", some s)
        | .term lctx (some t) => do
          let s ← ProofSnapshot.create ctx lctx env? [] rootGoals? [t]
          pure ("\n".intercalate <| (← s.ppGoals).map fun s => s!"{s}", some s)
        | .term _ none => unreachable!
        let proofStateId ← proofState.mapM recordProofSnapshot
        return Sorry.of goal pos endPos proofStateId

def ppTactic (ctx : ContextInfo) (stx : Syntax) : IO Format :=
  ctx.runMetaM {} try
    Lean.PrettyPrinter.ppTactic ⟨stx⟩
  catch _ =>
    pure "<failed to pretty print>"

def tactics (trees : List InfoTree) (env? : Option Environment) : M m (List Tactic) :=
  trees.flatMap InfoTree.tactics |>.mapM
    fun ⟨ctx, stx, rootGoals, goals, pos, endPos, ns⟩ => do
      let proofState := some (← ProofSnapshot.create ctx none env? goals rootGoals)
      let goals := s!"{(← ctx.ppGoals goals)}".trimAscii.toString
      let tactic := Format.pretty (← ppTactic ctx stx)
      let proofStateId ← proofState.mapM recordProofSnapshot
      return Tactic.of goals tactic pos endPos proofStateId ns

def collectRootGoalsAsSorries (trees : List InfoTree) (env? : Option Environment) : M m (List Sorry) := do
  trees.flatMap InfoTree.rootGoals |>.mapM
    fun ⟨ctx, goals, pos⟩ => do
      let proofState := some (← ProofSnapshot.create ctx none env? goals goals)
      let goals := s!"{(← ctx.ppGoals goals)}".trimAscii.toString
      let proofStateId ← proofState.mapM recordProofSnapshot
      return Sorry.of goals pos pos proofStateId


private def collectFVarsAux : Expr → NameSet
  | .fvar fvarId => NameSet.empty.insert fvarId.name
  | .app fm arg => (collectFVarsAux fm).merge $ collectFVarsAux arg
  | .lam _ binderType body _ => (collectFVarsAux binderType).merge $ collectFVarsAux body
  | .forallE _ binderType body _ => (collectFVarsAux binderType).merge $ collectFVarsAux body
  | .letE _ type value body _ => ((collectFVarsAux type).merge $ collectFVarsAux value).merge $ collectFVarsAux body
  | .mdata _ expr => collectFVarsAux expr
  | .proj _ _ struct => collectFVarsAux struct
  | _ => NameSet.empty

/-- Collect all fvars in the expression, and return their names. -/
private def collectFVars (e : Expr) : MetaM (Array Expr) := do
  let names := collectFVarsAux e
  let mut fvars := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then
      continue
    if names.contains ldecl.fvarId.name then
      fvars := fvars.push $ .fvar ldecl.fvarId
  return fvars


private def abstractAllLambdaFVars (e : Expr) : MetaM Expr := do
  let mut e' := e
  while e'.hasFVar do
    let fvars ← collectFVars e'
    if fvars.isEmpty then
      break
    e' ← Meta.mkLambdaFVars fvars e'
  return e'

/--
Evaluates the current status of a proof, returning a string description.
Main states include:
- "Completed": Proof is complete and type checks successfully
- "Incomplete": When goals remain, or proof contains sorry/metavariables
- "Error": When kernel type checking errors occur

Inspired by LeanDojo REPL's status tracking.
-/
def getProofStatus (proofState : ProofSnapshot) : M m String := do
  match proofState.tacticState.goals with
    | [] =>
      let res := proofState.runMetaM do
        match proofState.rootGoals with
        | [goalId] =>
          goalId.withContext do
          match proofState.metaState.mctx.getExprAssignmentCore? goalId with
          | none => return "Error: Goal not assigned"
          | some pf => do
            let pf ← instantiateMVars pf

            -- First check that the proof has the expected type
            let pft ← Meta.inferType pf >>= instantiateMVars
            let expectedType ← Meta.inferType (mkMVar goalId) >>= instantiateMVars
            unless (← Meta.isDefEq pft expectedType) do
              return s!"Error: proof has type {pft} but root goal has type {expectedType}"

            let pf ← abstractAllLambdaFVars pf
            let pft ← Meta.inferType pf >>= instantiateMVars

            if pf.hasExprMVar then
              return "Incomplete: contains metavariable(s)"

            -- Find all level parameters
            let usedLevels := collectLevelParams {} pft
            let usedLevels := collectLevelParams usedLevels pf

            let decl := Declaration.defnDecl {
              name := Name.anonymous,
              type := pft,
              value := pf,
              levelParams := usedLevels.params.toList,
              hints := ReducibilityHints.opaque,
              safety := DefinitionSafety.safe
            }

            try
              let _ ← addDecl decl
            catch ex =>
              return s!"Error: kernel type check failed: {← ex.toMessageData.toString}"

            if pf.hasSorry then
              return "Incomplete: contains sorry"
            return "Completed"

        | _ => return "Not verified: more than one initial goal"
      return (← res).fst

    | _ => return "Incomplete: open goals remain"

/-- Record a `ProofSnapshot` and generate a JSON response for it. -/
def createProofStepReponse (proofState : ProofSnapshot) (old? : Option ProofSnapshot := none) :
    M m ProofStepResponse := do
  let messages := proofState.newMessages old?
  let messages ← messages.mapM fun m => Message.of m
  let traces ← proofState.newTraces old?
  let trees := proofState.newInfoTrees old?
  let trees ← match old? with
  | some old => do
    let (ctx, _) ← old.runMetaM do return { ← CommandContextInfo.save with }
    let ctx := PartialContextInfo.commandCtx ctx
    pure <| trees.map fun t => InfoTree.context ctx t
  | none => pure trees
  -- For debugging purposes, sometimes we print out the trees here:
  -- trees.forM fun t => do IO.println (← t.format)
  let sorries ← sorries trees none (some proofState.rootGoals)
  let id ← recordProofSnapshot proofState
  return {
    proofState := id
    goals := (← proofState.ppGoals).map fun s => s!"{s}"
    messages
    sorries
    traces
    proofStatus := (← getProofStatus proofState) }

/-- Pickle a `CommandSnapshot`, generating a JSON response. -/
def pickleCommandSnapshot (n : PickleEnvironment) : M m (CommandResponse ⊕ Error) := do
  match (← get).cmdStates[n.env]? with
  | none => return .inr ⟨"Unknown environment."⟩
  | some env =>
    discard <| env.pickle n.pickleTo
    return .inl { env := n.env }

/-- Unpickle a `CommandSnapshot`, generating a JSON response. -/
def unpickleCommandSnapshot (n : UnpickleEnvironment) : M IO CommandResponse := do
  let (env, _) ← CommandSnapshot.unpickle n.unpickleEnvFrom
  let env ← recordCommandSnapshot env
  return { env }

/-- Pickle a `ProofSnapshot`, generating a JSON response. -/
-- This generates a new identifier, which perhaps is not what we want?
def pickleProofSnapshot (n : PickleProofState) : M m (ProofStepResponse ⊕ Error) := do
  match (← get).proofStates[n.proofState]? with
  | none => return .inr ⟨"Unknown proof State."⟩
  | some proofState =>
    discard <| proofState.pickle n.pickleTo
    return .inl (← createProofStepReponse proofState)

/-- Unpickle a `ProofSnapshot`, generating a JSON response. -/
def unpickleProofSnapshot (n : UnpickleProofState) : M IO (ProofStepResponse ⊕ Error) := do
  let (cmdSnapshot?, notFound) ← do match n.env with
  | none => pure (none, false)
  | some i => do match (← get).cmdStates[i]? with
    | some env => pure (some env, false)
    | none => pure (none, true)
  if notFound then
    return .inr ⟨"Unknown environment."⟩
  let (proofState, _) ← ProofSnapshot.unpickle n.unpickleProofStateFrom cmdSnapshot?
  Sum.inl <$> createProofStepReponse proofState


namespace KernelAudit

def allowedT0 : List Name := [`propext, `Classical.choice, `Quot.sound]

/--
Standalone DFS axiom collector over `env.setExporting false`.
Does not rely on `Lean.collectAxioms` / `exportedAxiomsExt` (avoids lean4#15226
under-reporting on mutual imported inductives in v4.30-v4.36 and lean4#8840
axiom-type skipping in <v4.23).
-/
partial def dfsAxioms (env : Environment) (stack : List Name)
    (visited : NameSet) (axioms : NameSet) : NameSet :=
  match stack with
  | [] => axioms
  | c :: rest =>
    if visited.contains c then
      dfsAxioms env rest visited axioms
    else
      let visited := visited.insert c
      match env.find? c with
      | none => dfsAxioms env rest visited axioms
      | some cinfo =>
        let axioms := match cinfo with
          | .axiomInfo _ => axioms.insert c
          | _ => axioms
        let next := Id.run do
          let mut acc := rest
          for dep in cinfo.type.getUsedConstants do
            if !visited.contains dep then acc := dep :: acc
          if let some val := cinfo.value? (allowOpaque := true) then
            for dep in val.getUsedConstants do
              if !visited.contains dep then acc := dep :: acc
          match cinfo with
          | .inductInfo iv =>
            for nm in iv.all do
              if !visited.contains nm then acc := nm :: acc
            for ctor in iv.ctors do
              if !visited.contains ctor then acc := ctor :: acc
          | .recInfo rv =>
            for rule in rv.rules do
              for dep in rule.rhs.getUsedConstants do
                if !visited.contains dep then acc := dep :: acc
          | _ => pure ()
          return acc
        dfsAxioms env next visited axioms

def collectAxiomsDFS (env : Environment) (decl : Name) : List Name :=
  let privEnv := env.setExporting false
  (dfsAxioms privEnv [decl] {} {}).toList

def stripLambdasExact (k : Nat) (e : Expr) : Option Expr :=
  match k, e with
  | 0, e => some e
  | k + 1, .lam _ _ body _ => stripLambdasExact k body
  | _, _ => none

def hasLargeElimCasesOn (kEnv : Kernel.Environment) (indName : Name) (iv : InductiveVal) : Bool :=
  match kEnv.find? (.str indName "casesOn") with
  | some cinfo => cinfo.levelParams.length == iv.levelParams.length + 1
  | none => false

def isCanonicalIndApp (indName : Name) (iv : InductiveVal) (totalBinders : Nat) (e : Expr) : Bool :=
  let expectedLevels := iv.levelParams.map Level.param
  let numArgs := iv.numParams + iv.numIndices
  match e.getAppFn with
  | .const fn ls =>
    if fn != indName || ls != expectedLevels then false
    else
      let args := e.getAppArgs
      if args.size != numArgs then false
      else
        Id.run do
          for j in [:numArgs] do
            if args[j]! != .bvar (totalBinders - 1 - j) then
              return false
          return true
  | _ => false

def isCanonicalCtorIdxImplBody (indName : Name) (iv : InductiveVal) (cinfo : ConstantInfo) : Bool :=
  if cinfo.levelParams != iv.levelParams then false
  else
    match cinfo.value? (allowOpaque := true) with
    | none => false
    | some val =>
      let expectedBinders := iv.numParams + iv.numIndices + 1
      match stripLambdasExact expectedBinders val with
      | some (.app (.app (.const ``getObjTagNat ls) indApp) (.bvar 0)) =>
        ls.length == 1 &&
        isCanonicalIndApp indName iv expectedBinders indApp
      | _ => false

def isCanonicalCtorIdxWrapperBody (kEnv : Kernel.Environment) (indName : Name) (iv : InductiveVal) (cinfo : ConstantInfo) : Bool :=
  match cinfo with
  | .defnInfo dv =>
    if dv.safety != .safe || dv.levelParams != iv.levelParams then false
    else
      let totalBinders := iv.numParams + iv.numIndices + 1
      match stripLambdasExact totalBinders dv.value with
      | none => false
      | some body =>
        let expectedLevels := Level.one :: iv.levelParams.map Level.param
        match body.getAppFn with
        | .const fn ls =>
          if fn != .str indName "casesOn" || ls != expectedLevels then false
          else
            let args := body.getAppArgs
            let expectedArgs := iv.numParams + 1 + iv.numIndices + 1 + iv.numCtors
            if args.size != expectedArgs then false
            else
              Id.run do
                for j in [:iv.numParams] do
                  if args[j]! != .bvar (totalBinders - 1 - j) then return false
                match stripLambdasExact (iv.numIndices + 1) args[iv.numParams]! with
                | some (.const ``Nat []) => pure ()
                | _ => return false
                for j in [:iv.numIndices] do
                  if args[iv.numParams + 1 + j]! != .bvar (iv.numIndices - j) then return false
                if args[iv.numParams + 1 + iv.numIndices]! != .bvar 0 then return false
                let mut cidx : Nat := 0
                for ctorName in iv.ctors do
                  let some (.ctorInfo cv) := kEnv.find? ctorName | return false
                  let alt := args[iv.numParams + 1 + iv.numIndices + 1 + cidx]!
                  match stripLambdasExact cv.numFields alt with
                  | some (.lit (.natVal v)) => if v != cidx then return false
                  | _ => return false
                  cidx := cidx + 1
                return true
        | _ => false
  | _ => false

def isAutoCtorIdxPair (env : Environment) (wasBefore : Name -> Bool) (indName : Name) : Bool :=
  if wasBefore indName then false
  else
    let kEnv := env.checked.get
    let privEnv := env.setExporting false
    let wName := .str indName "ctorIdx"
    let iName := .str wName "_impl"
    match kEnv.find? indName, kEnv.find? wName, privEnv.find? iName with
    | some (.inductInfo iv), some wInfo, some iInfo =>
      iv.numCtors >= 2 &&
      !iv.isUnsafe &&
      hasLargeElimCasesOn kEnv indName iv &&
      (Lean.Compiler.getImplementedBy? env wName == some iName) &&
      (Lean.Compiler.getImplementedBy? env iName).isNone &&
      isCanonicalCtorIdxWrapperBody kEnv indName iv wInfo &&
      isCanonicalCtorIdxImplBody indName iv iInfo
    | _, _, _ => false

def isAutoCtorIdxImpl (env : Environment) (wasBefore : Name -> Bool) (n : Name) (_ : ConstantInfo) : Bool :=
  match n with
  | .str (.str indName "ctorIdx") "_impl" => isAutoCtorIdxPair env wasBefore indName
  | _ => false

def isAutoCtorIdxWrapper (env : Environment) (wasBefore : Name -> Bool) (n : Name) : Bool :=
  match n with
  | .str indName "ctorIdx" => isAutoCtorIdxPair env wasBefore indName
  | _ => false

def constKind : ConstantInfo -> String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "recursor"

def evalConstInEnv (env : Environment) (wasBefore : Name -> Bool) (source : String) (n : Name) (cinfo : ConstantInfo) : KernelAxiomFinding :=
  let axs := collectAxiomsDFS env n
  let hasSorry := axs.contains `sorryAx
  let extra := axs.filter (fun a => !allowedT0.contains a)
  let isUns := cinfo.isUnsafe && !isAutoCtorIdxImpl env wasBefore n cinfo
  let isPart := cinfo.isPartial
  let hasImplBy := (Lean.Compiler.getImplementedBy? env n).isSome && !isAutoCtorIdxWrapper env wasBefore n
  let hasExt := Lean.isExtern env n
  let hasInit :=
    Lean.hasInitAttr env n ||
    Lean.isIOUnitInitFn env n ||
    (Lean.getInitFnNameFor? env n).isSome
  let verdict :=
    if hasSorry then "REJECT_SORRY_AX"
    else if isUns then "REJECT_UNSAFE"
    else if hasImplBy then "REJECT_IMPLEMENTED_BY"
    else if hasExt then "REJECT_EXTERN"
    else if hasInit then "REJECT_INIT_ATTR"
    else if !extra.isEmpty then "REJECT_NON_T0_AXIOM"
    else "ACCEPT_T0"
  {
    decl := n.toString
    kind := constKind cinfo
    source := source
    isUnsafe := isUns
    isPartial := isPart
    hasImplementedBy := hasImplBy
    hasExtern := hasExt
    hasInitAttr := hasInit
    axioms := (axs.map (·.toString)).toArray
    nonStandardAxioms := (extra.map (·.toString)).toArray
    hasSorryAx := hasSorry
    verdict := verdict
  }

def auditCommandAndTrees (envBefore envAfter : Environment) (trees : List InfoTree) : IO KernelAuditSummary := do
  let kBefore := envBefore.checked.get
  let kAfter := envAfter.checked.get
  let wasBefore (n : Name) : Bool :=
    kBefore.constants.contains n || envBefore.constants.contains n

  let mut seen : NameSet := {}
  let mut rawFindings : Array KernelAxiomFinding := #[]
  let mut transCount : Nat := 0
  let mut retroCount : Nat := 0

  -- Pass A1: Kernel stage-2 U elab stage-2 union (ZERO name-based skip filters)
  let stage2Decls := kAfter.constants.foldStage2 (fun acc n cinfo => acc.push (n, cinfo)) #[]
  let allStage2 := envAfter.constants.map₂.toList.foldl (fun acc p => acc.push p) stage2Decls
  for (n, cinfo) in allStage2 do
    if !wasBefore n && !seen.contains n then
      seen := seen.insert n
      rawFindings := rawFindings.push (evalConstInEnv envAfter wasBefore "passA_new" n cinfo)
      if Lean.isStructure envAfter n then
        for field in Lean.getStructureFields envAfter n do
          if let some defFn := Lean.getDefaultFnForField? envAfter n field then
            if !seen.contains defFn then
              if let some defInfo := envAfter.find? defFn then
                seen := seen.insert defFn
                rawFindings := rawFindings.push (evalConstInEnv envAfter wasBefore "passA_struct_default" defFn defInfo)

  -- Pass A2: Retroactive attribute diff on pre-existing constants
  let privAfter := envAfter.setExporting false
  let implAfterMap := (Lean.Compiler.implementedByAttr.ext.getState envAfter).2
  for (n, implFn) in implAfterMap.toList do
    if wasBefore n && !seen.contains n then
      if Lean.Compiler.getImplementedBy? envBefore n != some implFn then
        seen := seen.insert n
        retroCount := retroCount + 1
        if let some cinfo := privAfter.find? n then
          rawFindings := rawFindings.push (evalConstInEnv envAfter wasBefore "passA2_retro_impl_by" n cinfo)

  let extAfterMap := (Lean.externAttr.ext.getState envAfter).2
  for (n, _) in extAfterMap.toList do
    if wasBefore n && !seen.contains n then
      if Lean.getExternAttrData? envBefore n != Lean.getExternAttrData? envAfter n then
        seen := seen.insert n
        retroCount := retroCount + 1
        if let some cinfo := privAfter.find? n then
          rawFindings := rawFindings.push (evalConstInEnv envAfter wasBefore "passA2_retro_extern" n cinfo)

  let initAfterMap := (Lean.regularInitAttr.ext.getState envAfter).2
  for (n, initFn) in initAfterMap.toList do
    if wasBefore n && !seen.contains n then
      if Lean.regularInitAttr.getParam? envBefore n != some initFn then
        seen := seen.insert n
        retroCount := retroCount + 1
        if let some cinfo := privAfter.find? n then
          rawFindings := rawFindings.push (evalConstInEnv envAfter wasBefore "passA2_retro_init" n cinfo)

  let builtinInitAfterMap := (Lean.builtinInitAttr.ext.getState envAfter).2
  for (n, initFn) in builtinInitAfterMap.toList do
    if wasBefore n && !seen.contains n then
      if Lean.builtinInitAttr.getParam? envBefore n != some initFn then
        seen := seen.insert n
        retroCount := retroCount + 1
        if let some cinfo := privAfter.find? n then
          rawFindings := rawFindings.push (evalConstInEnv envAfter wasBefore "passA2_retro_builtin_init" n cinfo)

  -- Pass B: InfoTree transient `ctx.env` & instantiated `TermInfo.expr` scan
  let mut directTermSorry : Bool := false
  for tree in trees do
    let pairs := tree.foldInfo (init := #[]) fun ctx info acc =>
      match info with
      | .ofCommandInfo _ => acc.push (ctx, info)
      | .ofTermInfo _ => acc.push (ctx, info)
      | _ => acc
    for (ctx, info) in pairs do
      match info with
      | .ofCommandInfo _ =>
        let kCtx := ctx.env.checked.get
        let ctxStage2 := kCtx.constants.foldStage2 (fun acc n cinfo => acc.push (n, cinfo)) #[]
        for (n, cinfo) in ctxStage2 do
          if !wasBefore n && !seen.contains n then
            seen := seen.insert n
            transCount := transCount + 1
            rawFindings := rawFindings.push (evalConstInEnv ctx.env wasBefore "passB_transient_cmd" n cinfo)
      | .ofTermInfo ti =>
        let e ← if ti.expr.hasMVar then ctx.runMetaM ti.lctx (Lean.instantiateMVars ti.expr) else pure ti.expr
        if e.hasSorry && !directTermSorry then
          directTermSorry := true
          transCount := transCount + 1
          rawFindings := rawFindings.push {
            decl := "<TermInfo:direct_sorry>"
            kind := "term"
            source := "passB_term_info"
            isUnsafe := false
            isPartial := false
            hasImplementedBy := false
            hasExtern := false
            hasInitAttr := false
            axioms := #["sorryAx"]
            nonStandardAxioms := #["sorryAx"]
            hasSorryAx := true
            verdict := "REJECT_SORRY_AX"
          }
        for c in e.getUsedConstants do
          if c != ``sorryAx && !seen.contains c then
            seen := seen.insert c
            let privCtxEnv := ctx.env.setExporting false
            if let some cinfo := privCtxEnv.find? c then
              let f := evalConstInEnv privCtxEnv wasBefore "passB_term_ref" c cinfo
              if !wasBefore c then
                transCount := transCount + 1
                rawFindings := rawFindings.push f
              else if f.hasSorryAx || !f.nonStandardAxioms.isEmpty then
                transCount := transCount + 1
                rawFindings := rawFindings.push {
                  f with
                  isUnsafe := false
                  hasImplementedBy := false
                  hasExtern := false
                  hasInitAttr := false
                  verdict := if f.hasSorryAx then "REJECT_SORRY_AX" else "REJECT_NON_T0_AXIOM"
                }
      | _ => pure ()

  let findings := rawFindings.qsort (fun a b => a.decl < b.decl)
  let mut sorryDecls : Array String := #[]
  let mut nonT0Decls : Array String := #[]
  let mut unsafeDecls : Array String := #[]
  let mut partialDecls : Array String := #[]
  let mut implByDecls : Array String := #[]
  let mut externDecls : Array String := #[]
  let mut initDecls : Array String := #[]
  for f in findings do
    if f.hasSorryAx then sorryDecls := sorryDecls.push f.decl
    if !f.nonStandardAxioms.isEmpty then nonT0Decls := nonT0Decls.push f.decl
    if f.isUnsafe then unsafeDecls := unsafeDecls.push f.decl
    if f.isPartial then partialDecls := partialDecls.push f.decl
    if f.hasImplementedBy then implByDecls := implByDecls.push f.decl
    if f.hasExtern then externDecls := externDecls.push f.decl
    if f.hasInitAttr then initDecls := initDecls.push f.decl
  return {
    trustedBase := (allowedT0.map (·.toString)).toArray
    auditedCount := findings.size
    transientCount := transCount
    retroactiveAttrCount := retroCount
    hasSorryAx := !sorryDecls.isEmpty
    hasNonT0Axiom := !nonT0Decls.isEmpty
    hasUnsafe := !unsafeDecls.isEmpty
    hasPartial := !partialDecls.isEmpty
    hasImplementedBy := !implByDecls.isEmpty
    hasExtern := !externDecls.isEmpty
    hasInitAttr := !initDecls.isEmpty
    sorryAxDecls := sorryDecls
    nonT0Decls := nonT0Decls
    unsafeDecls := unsafeDecls
    partialDecls := partialDecls
    implementedByDecls := implByDecls
    externDecls := externDecls
    initAttrDecls := initDecls
    findings := findings
  }

def isRejected (ka : KernelAuditSummary) : Bool :=
  ka.hasSorryAx || ka.hasNonT0Axiom || ka.hasUnsafe ||
  ka.hasImplementedBy || ka.hasExtern || ka.hasInitAttr

/--
Memoized cycle-safe check for whether `decl` transitively uses `sorryAx`.
`clean` holds constants proven sorry-free in `privEnv`; `dirty` holds constants
proven to reach `sorryAx`. When DFS terminates without reaching `sorryAx` or
`dirty`, the entire explored `visited` component is closed and sorry-free, so
all nodes in `visited` are merged into `clean`.
-/
partial def usesSorryAxCached (privEnv : Environment) (decl : Name)
    (clean dirty : NameSet) : Bool × NameSet × NameSet :=
  if decl == ``sorryAx || dirty.contains decl then
    (true, clean, dirty)
  else if clean.contains decl then
    (false, clean, dirty)
  else
    let rec go (stack : List Name) (visited : NameSet) : Bool × NameSet :=
      match stack with
      | [] => (false, visited)
      | n :: rest =>
        if n == ``sorryAx || dirty.contains n then
          (true, visited)
        else if clean.contains n || visited.contains n then
          go rest visited
        else
          let visited := visited.insert n
          let next :=
            match privEnv.find? n with
            | none => rest
            | some cinfo =>
              let acc := cinfo.type.foldConsts rest fun c a =>
                if clean.contains c || visited.contains c then a else c :: a
              let acc := match cinfo.value? (allowOpaque := true) with
                | some v => v.foldConsts acc fun c a =>
                  if clean.contains c || visited.contains c then a else c :: a
                | none => acc
              match cinfo with
              | .inductInfo iv =>
                let acc := iv.all.foldl (fun a nm => if clean.contains nm || visited.contains nm then a else nm :: a) acc
                iv.ctors.foldl (fun a ctor => if clean.contains ctor || visited.contains ctor then a else ctor :: a) acc
              | .recInfo rv =>
                rv.rules.foldl (fun a rule =>
                  rule.rhs.foldConsts a fun c a' =>
                    if clean.contains c || visited.contains c then a' else c :: a') acc
              | _ => acc
          go next visited
    let (found, visited) := go [decl] {}
    if found then
      (true, clean, dirty.insert decl)
    else
      let clean' := visited.foldl (fun acc n => acc.insert n) clean
      (false, clean', dirty)

/--
Lightweight default-mode fallback: when `InfoTree.sorries` is empty, detect
kernel-level `sorryAx` (e.g. `sorryAx False true` with `set_option warn.sorry false`)
using memoized `sorryAx`-only reachability (`cleanCache` persisted per `env` for
constants in `envAfter`), skipping Pass A2 attribute scans, `ctorIdx` checks,
and non-`sorryAx` axiom collection.
-/
def findKernelSorryFallback (envBefore envAfter : Environment) (trees : List InfoTree)
    (cleanCache : NameSet) : IO (List Sorry × NameSet) := do
  let kBefore := envBefore.checked.get
  let kAfter := envAfter.checked.get
  let privAfter := envAfter.setExporting false
  let wasBefore (n : Name) : Bool :=
    kBefore.constants.contains n || envBefore.constants.contains n

  let mut clean := cleanCache
  let mut dirty : NameSet := {}
  let mut checked : NameSet := {}
  let mut sorryDecls : Array String := #[]
  let mut directTermSorry : Bool := false

  -- Pass A1: newly added declarations in envAfter (+ structure field default fns)
  let stage2Decls := kAfter.constants.foldStage2 (fun acc n _ => acc.push n) #[]
  let allStage2 := envAfter.constants.map₂.toList.foldl (fun acc p => acc.push p.1) stage2Decls
  for n in allStage2 do
    if !wasBefore n && !checked.contains n then
      checked := checked.insert n
      let (hasS, clean', dirty') := usesSorryAxCached privAfter n clean dirty
      clean := clean'
      dirty := dirty'
      if hasS then sorryDecls := sorryDecls.push n.toString
      if Lean.isStructure envAfter n then
        for field in Lean.getStructureFields envAfter n do
          if let some defFn := Lean.getDefaultFnForField? envAfter n field then
            if !checked.contains defFn then
              checked := checked.insert defFn
              let (hasDefS, clean'', dirty'') := usesSorryAxCached privAfter defFn clean dirty
              clean := clean''
              dirty := dirty''
              if hasDefS then sorryDecls := sorryDecls.push defFn.toString

  -- Pass B: InfoTree transient `ctx.env` & `TermInfo.expr` scan.
  -- Only constants present in `privAfter` are merged into persistent `clean`
  -- so transient names (absent from `envAfter`) can never poison future turns.
  for tree in trees do
    let pairs := tree.foldInfo (init := #[]) fun ctx info acc =>
      match info with
      | .ofCommandInfo _ => acc.push (ctx, info)
      | .ofTermInfo _ => acc.push (ctx, info)
      | _ => acc
    for (ctx, info) in pairs do
      match info with
      | .ofCommandInfo _ =>
        let kCtx := ctx.env.checked.get
        let ctxStage2 := kCtx.constants.foldStage2 (fun acc n _ => acc.push n) #[]
        let privCtxEnv := ctx.env.setExporting false
        for n in ctxStage2 do
          if !wasBefore n && !checked.contains n then
            checked := checked.insert n
            if (privAfter.find? n).isSome then
              let (hasS, clean', dirty') := usesSorryAxCached privAfter n clean dirty
              clean := clean'
              dirty := dirty'
              if hasS then sorryDecls := sorryDecls.push n.toString
            else
              let (hasS, _, dirty') := usesSorryAxCached privCtxEnv n clean dirty
              dirty := dirty'
              if hasS then sorryDecls := sorryDecls.push n.toString
      | .ofTermInfo ti =>
        let e ← if ti.expr.hasMVar then ctx.runMetaM ti.lctx (Lean.instantiateMVars ti.expr) else pure ti.expr
        if e.hasSorry then
          directTermSorry := true
        for c in e.getUsedConstants do
          if c != ``sorryAx && !checked.contains c then
            checked := checked.insert c
            if (privAfter.find? c).isSome then
              let (hasS, clean', dirty') := usesSorryAxCached privAfter c clean dirty
              clean := clean'
              dirty := dirty'
              if hasS then sorryDecls := sorryDecls.push c.toString
            else
              let privCtxEnv := ctx.env.setExporting false
              if (privCtxEnv.find? c).isSome then
                let (hasS, _, dirty') := usesSorryAxCached privCtxEnv c clean dirty
                dirty := dirty'
                if hasS then sorryDecls := sorryDecls.push c.toString
      | _ => pure ()

  let sortedNamed := sorryDecls.qsort (· < ·)
  let reportDecls :=
    if sortedNamed.isEmpty && directTermSorry then #["<TermInfo:direct_sorry>"]
    else sortedNamed
  let out := reportDecls.toList.map fun d =>
    { pos := ⟨1, 0⟩
      endPos := ⟨1, 0⟩
      goal := s!"declaration '{d}' uses 'sorryAx'"
      proofState := none }
  return (out, clean)

end KernelAudit

/--
Run a command, returning the id of the new environment, and any messages and sorries.
-/
def runCommand (s : Command) : M IO (CommandResponse ⊕ Error) := do
  let (cmdSnapshot?, notFound) ← do match s.env with
  | none => pure (none, false)
  | some i => do match (← get).cmdStates[i]? with
    | some env => pure (some env, false)
    | none => pure (none, true)
  if notFound then
    return .inr ⟨"Unknown environment."⟩
  let initialCmdState? := cmdSnapshot?.map fun c => c.cmdState
  let (initialCmdState, cmdState, messages, trees) ← try
    IO.processInput s.cmd initialCmdState?
  catch ex =>
    return .inr ⟨ex.toString⟩
  let messages ← messages.mapM fun m => Message.of m
  -- For debugging purposes, sometimes we print out the trees here:
  -- trees.forM fun t => do IO.println (← t.format)
  let kernelAudit ← match s.strictAudit with
  | some true =>
    let ka ← KernelAudit.auditCommandAndTrees initialCmdState.env cmdState.env trees
    if KernelAudit.isRejected ka then
      return .inr ⟨s!"KERNEL_AUDIT_REJECTED: {(toJson ka).compress}"⟩
    pure (some ka)
  | _ => pure none
  let sorries ← sorries trees initialCmdState.env none
  let sorries ← match s.rootGoals with
  | some true => pure (sorries ++ (← collectRootGoalsAsSorries trees initialCmdState.env))
  | _ => pure sorries
  let initialCleanCache : Lean.NameSet ← match s.env with
    | none => pure {}
    | some i => pure ((← get).sorryFreeCaches[i]?.getD {})
  let (sorries, updatedCleanCache) ← match s.strictAudit with
  | some true => pure (sorries, initialCleanCache)
  | _ =>
    let hasError := messages.any fun m => match m.severity with | .error => true | _ => false
    if sorries.isEmpty && !hasError then
      KernelAudit.findKernelSorryFallback initialCmdState.env cmdState.env trees initialCleanCache
    else
      pure (sorries, initialCleanCache)
  let tactics ← match s.allTactics with
  | some true => tactics trees initialCmdState.env
  | _ => pure []
  let cmdSnapshot :=
  { cmdState
    cmdContext := (cmdSnapshot?.map fun c => c.cmdContext).getD
      { fileName := "",
        fileMap := default,
        snap? := none,
        cancelTk? := none } }
  let env ← recordCommandSnapshot cmdSnapshot updatedCleanCache
  let jsonTrees := match s.infotree with
  | some "full" => trees
  | some "tactics" => trees.flatMap InfoTree.retainTacticInfo
  | some "original" => trees.flatMap InfoTree.retainTacticInfo |>.flatMap InfoTree.retainOriginal
  | some "substantive" => trees.flatMap InfoTree.retainTacticInfo |>.flatMap InfoTree.retainSubstantive
  | _ => []
  let infotree ← if jsonTrees.isEmpty then
    pure none
  else
    pure <| some <| Json.arr (← jsonTrees.toArray.mapM fun t => t.toJson none)
  return .inl
    { env,
      messages,
      sorries,
      tactics
      infotree
      kernelAudit }

def processFile (s : File) : M IO (CommandResponse ⊕ Error) := do
  try
    let cmd ← IO.FS.readFile s.path
    runCommand { s with env := s.env, cmd }
  catch e =>
    pure <| .inr ⟨e.toString⟩

/--
Run a single tactic, returning the id of the new proof statement, and the new goals.
-/
-- TODO detect sorries?
def runProofStep (s : ProofStep) : M IO (ProofStepResponse ⊕ Error) := do
  match (← get).proofStates[s.proofState]? with
  | none => return .inr ⟨"Unknown proof state."⟩
  | some proofState =>
    try
      let proofState' ← proofState.runString s.tactic
      return .inl (← createProofStepReponse proofState' proofState)
    catch ex =>
      return .inr ⟨"Lean error:\n" ++ ex.toString⟩

end REPL

open REPL

/-- Get lines from stdin until a blank line is entered. -/
partial def getLines : IO String := do
  let line ← (← IO.getStdin).getLine
  if line.trimAscii.isEmpty then
    return line
  else
    return line.trimAsciiEnd.toString ++ (← getLines)

instance [ToJson α] [ToJson β] : ToJson (α ⊕ β) where
  toJson x := match x with
  | .inl a => toJson a
  | .inr b => toJson b

/-- Commands accepted by the REPL. -/
inductive Input
| command : REPL.Command → Input
| file : REPL.File → Input
| proofStep : REPL.ProofStep → Input
| pickleEnvironment : REPL.PickleEnvironment → Input
| unpickleEnvironment : REPL.UnpickleEnvironment → Input
| pickleProofSnapshot : REPL.PickleProofState → Input
| unpickleProofSnapshot : REPL.UnpickleProofState → Input

/-- Parse a user input string to an input command. -/
def parse (query : String) : IO Input := do
  let json := Json.parse query
  match json with
  | .error e => throw <| IO.userError <| toString <| toJson <|
      (⟨"Could not parse JSON:\n" ++ e⟩ : Error)
  | .ok j => match fromJson? j with
    | .ok (r : REPL.ProofStep) => return .proofStep r
    | .error _ => match fromJson? j with
    | .ok (r : REPL.PickleEnvironment) => return .pickleEnvironment r
    | .error _ => match fromJson? j with
    | .ok (r : REPL.UnpickleEnvironment) => return .unpickleEnvironment r
    | .error _ => match fromJson? j with
    | .ok (r : REPL.PickleProofState) => return .pickleProofSnapshot r
    | .error _ => match fromJson? j with
    | .ok (r : REPL.UnpickleProofState) => return .unpickleProofSnapshot r
    | .error _ => match fromJson? j with
    | .ok (r : REPL.Command) => return .command r
    | .error _ => match fromJson? j with
    | .ok (r : REPL.File) => return .file r
    | .error e => throw <| IO.userError <| toString <| toJson <|
        (⟨"Could not parse as a valid JSON command:\n" ++ e⟩ : Error)

/-- Avoid buffering the output. -/
def printFlush [ToString α] (s : α) : IO Unit := do
  let out ← IO.getStdout
  out.putStr (toString s)
  out.flush -- Flush the output

/-- Read-eval-print loop for Lean. -/
unsafe def repl : IO Unit :=
  StateT.run' loop {}
where loop : M IO Unit := do
  let query ← getLines
  if query = "" then
    return ()
  if query.startsWith "#" || query.startsWith "--" then loop else
  IO.println <| toString <| ← match ← parse query with
  | .command r => pure <| toJson (← runCommand r)
  | .file r => pure <| toJson (← processFile r)
  | .proofStep r => pure <| toJson (← runProofStep r)
  | .pickleEnvironment r => pure <| toJson (← pickleCommandSnapshot r)
  | .unpickleEnvironment r => pure <| toJson (← unpickleCommandSnapshot r)
  | .pickleProofSnapshot r => pure <| toJson (← pickleProofSnapshot r)
  | .unpickleProofSnapshot r => pure <| toJson (← unpickleProofSnapshot r)
  printFlush "\n" -- easier to parse the output if there are blank lines
  loop

/-- Main executable function, run as `lake exe repl`. -/
unsafe def main (_ : List String) : IO Unit := do
  initSearchPath (← Lean.findSysroot)
  repl
