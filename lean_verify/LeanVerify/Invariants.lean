import LeanVerify.Transitions
namespace LeanVerify
def heritagepass_aiWithinQuota (st : NodeGuardState) : Prop :=
  st.spent <= heritagepass_aiQuotaCap
end LeanVerify
