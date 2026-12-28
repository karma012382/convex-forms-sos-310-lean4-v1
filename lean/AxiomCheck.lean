import ConvexDecic310
import Lean.Util.CollectAxioms
open Lean
set_option maxHeartbeats 100000000
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for mn in env.header.moduleNames, data in env.header.moduleData do
    if (`ConvexDecic310).isPrefixOf mn then
      modules := modules + 1
      logInfo m!"MODULE {mn} {data.constNames.size}"
      for nm in data.constNames do
        let ax ← collectAxioms nm
        for a in ax do
          unless allowed.contains a do
            throwError "unexpected axiom for {nm}: {a}"
        count := count + 1
        logInfo m!"AUDITED {nm} {ax}"
  unless count > 0 do throwError "empty audit"
  logInfo m!"AUDIT_OK modules={modules} declarations={count}"
#print convex_decic3_sos_explicit
#print ConvexDecic310.corrected
#print axioms convex_decic3_sos_explicit
#print axioms corrected_sos
