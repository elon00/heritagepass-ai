import LeanVerify.Correctness
namespace LeanVerify
def heritagepass_aiInitNode : NodeGuardState := { paused := false, spent := 0, usedNonces := [] }
example : (heritagepass_aiExecute heritagepass_aiInitNode 101 5 true).isSome = true := by decide
example : heritagepass_aiExecute heritagepass_aiInitNode 101 5 false = none := by decide
example : heritagepass_aiExecute { heritagepass_aiInitNode with usedNonces := [101] } 101 5 true = none := by decide
end LeanVerify
