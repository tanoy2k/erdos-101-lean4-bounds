import FourPointLines
import Lean.Util.CollectAxioms

/-! Checks every constant declared in the package modules, not only the named theorems, against the
three standard ones.  Anything else is an error. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut mods : Nat := 0
  let mut total : Nat := 0
  let mut thms : Nat := 0
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if (`FourPointLines).isPrefixOf m then
      mods := mods + 1
      for c in d.constNames do
        total := total + 1
        if let some (.thmInfo _) := env.find? c then
          unless c.isInternal do thms := thms + 1
        if let some (.axiomInfo _) := env.find? c then throwError "assumption declared: {c}"
        for a in ← liftCoreM (collectAxioms c) do
          unless ok.contains a do throwError "{c} uses {a}"
  logInfo m!"modules {mods}, constants checked {total}, theorems {thms}, nonstandard assumptions 0"
