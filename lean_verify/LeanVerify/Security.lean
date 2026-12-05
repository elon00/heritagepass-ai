import LeanVerify.Invariants
namespace LeanVerify
theorem heritagepass_ai_paused_fail_closed (st : NodeGuardState) (n c : Nat) (sig : Bool)
    (hP : st.paused = true) : heritagepass_aiExecute st n c sig = none := by
  simp [heritagepass_aiExecute, hP]

theorem heritagepass_ai_bad_sig_fail_closed (st : NodeGuardState) (n c : Nat) :
    heritagepass_aiExecute st n c false = none := by
  simp [heritagepass_aiExecute]

theorem heritagepass_ai_replay_rejected (st : NodeGuardState) (n c : Nat) (sig : Bool)
    (hSeen : st.usedNonces.contains n = true) : heritagepass_aiExecute st n c sig = none := by
  unfold heritagepass_aiExecute
  rw [hSeen]
  simp
end LeanVerify
