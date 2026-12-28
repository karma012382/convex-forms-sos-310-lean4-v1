module
public import ConvexDecic310.Expand
public import ConvexDecic310.MixA
public import ConvexDecic310.MixB

@[expose] public section
open Finset MvPolynomial
noncomputable section
namespace ConvexDecic310.Plane
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option linter.unusedVariables false

lemma mx0_0 (u x : V) : moment2 0 0 u x = 1 := by
  simp only [moment2,pow_zero,mul_one,ave_one]

theorem average_identity (u x : V) :
    1287 * ave (fun s => body (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) (s ⬝ᵥ u) (s ⬝ᵥ x)) =
    target (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have getM (a b : ℕ) : ave (fun s => (s ⬝ᵥ u)^a * (s ⬝ᵥ x)^b) = moment2 a b u x := rfl
  simp only [body,ave_add,ave_mul,getM]
  simp only [mx0_0,mx1_1,mx2_2,mx3_3,mx4_4,mx5_5,mx6_6,mx7_7,mx8_8,mx9_9,mx10_10,mx0_2,mx1_3,mx2_4,mx3_5,mx4_6,mx5_7,mx6_8,mx7_9,mx8_10,mx2_0,mx3_1,mx4_2,mx5_3,mx6_4,mx7_5,mx8_6,mx9_7,mx10_8,mx0_4,mx1_5,mx2_6,mx3_7,mx4_8,mx5_9,mx6_10,mx4_0,mx5_1,mx6_2,mx7_3,mx8_4,mx9_5,mx10_6,mx0_6,mx1_7,mx2_8,mx3_9,mx4_10,mx6_0,mx7_1,mx8_2,mx9_3,mx10_4,mx0_8,mx1_9,mx2_10,mx8_0,mx9_1,mx10_2,mx0_10,mx10_0,target]
  ring

end ConvexDecic310.Plane
