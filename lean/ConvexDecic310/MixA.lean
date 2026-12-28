module
public import ConvexDecic310.Deriv
public import ConvexDecic310.SphereA

@[expose] public section
open Finset MvPolynomial
noncomputable section
namespace ConvexDecic310.Plane
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option linter.unusedVariables false

lemma mx2_0 (u x : V) : moment2 2 0 u x =
    (fun U X D : ℝ => (((1 / 3):ℝ) * X^0) * (U^1 * D^0)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  simp only [moment2,pow_zero,mul_one,sphere1]
  ring

lemma mx1_1 (u x : V) : moment2 1 1 u x =
    (fun U X D : ℝ => (((1 / 3):ℝ) * X^0) * (U^0 * D^1)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 1 0 u x (fun U X D : ℝ => (((1 / 3):ℝ) * X^0) * (U^1 * D^0)) (fun v => mx2_0 v x) (fun U X D : ℝ => (((1 / 3):ℝ) * X^0) * (U^0 * D^1))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 1).mul (hd.pow 0)).const_mul (((1 / 3):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx0_2 (u x : V) : moment2 0 2 u x =
    (fun U X D : ℝ => (((1 / 3):ℝ) * X^1) * (U^0 * D^0)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  simp only [moment2,pow_zero,one_mul,sphere1]
  ring

lemma mx4_0 (u x : V) : moment2 4 0 u x =
    (fun U X D : ℝ => (((1 / 5):ℝ) * X^0) * (U^2 * D^0)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  simp only [moment2,pow_zero,mul_one,sphere2]
  ring

lemma mx3_1 (u x : V) : moment2 3 1 u x =
    (fun U X D : ℝ => (((1 / 5):ℝ) * X^0) * (U^1 * D^1)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 3 0 u x (fun U X D : ℝ => (((1 / 5):ℝ) * X^0) * (U^2 * D^0)) (fun v => mx4_0 v x) (fun U X D : ℝ => (((1 / 5):ℝ) * X^0) * (U^1 * D^1))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 2).mul (hd.pow 0)).const_mul (((1 / 5):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx1_3 (u x : V) : moment2 1 3 u x =
    (fun U X D : ℝ => (((1 / 5):ℝ) * X^1) * (U^0 * D^1)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 1 3 u x = moment2 3 1 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx3_1,dotProduct_comm x u]
  ring

lemma mx2_2 (u x : V) : moment2 2 2 u x =
    (fun U X D : ℝ => ((((1 / 15):ℝ) * X^1) * (U^1 * D^0) + (((2 / 15):ℝ) * X^0) * (U^0 * D^2))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 2 1 u x (fun U X D : ℝ => (((1 / 5):ℝ) * X^0) * (U^1 * D^1)) (fun v => mx3_1 v x) (fun U X D : ℝ => ((((1 / 15):ℝ) * X^1) * (U^1 * D^0) + (((2 / 15):ℝ) * X^0) * (U^0 * D^2)))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 1).mul (hd.pow 1)).const_mul (((1 / 5):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx0_4 (u x : V) : moment2 0 4 u x =
    (fun U X D : ℝ => (((1 / 5):ℝ) * X^2) * (U^0 * D^0)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  simp only [moment2,pow_zero,one_mul,sphere2]
  ring

lemma mx6_0 (u x : V) : moment2 6 0 u x =
    (fun U X D : ℝ => (((1 / 7):ℝ) * X^0) * (U^3 * D^0)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  simp only [moment2,pow_zero,mul_one,sphere3]
  ring

lemma mx5_1 (u x : V) : moment2 5 1 u x =
    (fun U X D : ℝ => (((1 / 7):ℝ) * X^0) * (U^2 * D^1)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 5 0 u x (fun U X D : ℝ => (((1 / 7):ℝ) * X^0) * (U^3 * D^0)) (fun v => mx6_0 v x) (fun U X D : ℝ => (((1 / 7):ℝ) * X^0) * (U^2 * D^1))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 3).mul (hd.pow 0)).const_mul (((1 / 7):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx1_5 (u x : V) : moment2 1 5 u x =
    (fun U X D : ℝ => (((1 / 7):ℝ) * X^2) * (U^0 * D^1)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 1 5 u x = moment2 5 1 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx5_1,dotProduct_comm x u]
  ring

lemma mx4_2 (u x : V) : moment2 4 2 u x =
    (fun U X D : ℝ => ((((1 / 35):ℝ) * X^1) * (U^2 * D^0) + (((4 / 35):ℝ) * X^0) * (U^1 * D^2))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 4 1 u x (fun U X D : ℝ => (((1 / 7):ℝ) * X^0) * (U^2 * D^1)) (fun v => mx5_1 v x) (fun U X D : ℝ => ((((1 / 35):ℝ) * X^1) * (U^2 * D^0) + (((4 / 35):ℝ) * X^0) * (U^1 * D^2)))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 2).mul (hd.pow 1)).const_mul (((1 / 7):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx2_4 (u x : V) : moment2 2 4 u x =
    (fun U X D : ℝ => ((((1 / 35):ℝ) * X^2) * (U^1 * D^0) + (((4 / 35):ℝ) * X^1) * (U^0 * D^2))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 2 4 u x = moment2 4 2 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx4_2,dotProduct_comm x u]
  ring

lemma mx3_3 (u x : V) : moment2 3 3 u x =
    (fun U X D : ℝ => ((((3 / 35):ℝ) * X^1) * (U^1 * D^1) + (((2 / 35):ℝ) * X^0) * (U^0 * D^3))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 3 2 u x (fun U X D : ℝ => ((((1 / 35):ℝ) * X^1) * (U^2 * D^0) + (((4 / 35):ℝ) * X^0) * (U^1 * D^2))) (fun v => mx4_2 v x) (fun U X D : ℝ => ((((3 / 35):ℝ) * X^1) * (U^1 * D^1) + (((2 / 35):ℝ) * X^0) * (U^0 * D^3)))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 2).mul (hd.pow 0)).const_mul (((1 / 35):ℝ) * X^1)).add (((hu.pow 1).mul (hd.pow 2)).const_mul (((4 / 35):ℝ) * X^0))
  convert hh using 1
  norm_num; ring

lemma mx0_6 (u x : V) : moment2 0 6 u x =
    (fun U X D : ℝ => (((1 / 7):ℝ) * X^3) * (U^0 * D^0)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  simp only [moment2,pow_zero,one_mul,sphere3]
  ring

lemma mx8_0 (u x : V) : moment2 8 0 u x =
    (fun U X D : ℝ => (((1 / 9):ℝ) * X^0) * (U^4 * D^0)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  simp only [moment2,pow_zero,mul_one,sphere4]
  ring

lemma mx7_1 (u x : V) : moment2 7 1 u x =
    (fun U X D : ℝ => (((1 / 9):ℝ) * X^0) * (U^3 * D^1)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 7 0 u x (fun U X D : ℝ => (((1 / 9):ℝ) * X^0) * (U^4 * D^0)) (fun v => mx8_0 v x) (fun U X D : ℝ => (((1 / 9):ℝ) * X^0) * (U^3 * D^1))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 4).mul (hd.pow 0)).const_mul (((1 / 9):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx1_7 (u x : V) : moment2 1 7 u x =
    (fun U X D : ℝ => (((1 / 9):ℝ) * X^3) * (U^0 * D^1)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 1 7 u x = moment2 7 1 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx7_1,dotProduct_comm x u]
  ring

lemma mx6_2 (u x : V) : moment2 6 2 u x =
    (fun U X D : ℝ => ((((1 / 63):ℝ) * X^1) * (U^3 * D^0) + (((2 / 21):ℝ) * X^0) * (U^2 * D^2))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 6 1 u x (fun U X D : ℝ => (((1 / 9):ℝ) * X^0) * (U^3 * D^1)) (fun v => mx7_1 v x) (fun U X D : ℝ => ((((1 / 63):ℝ) * X^1) * (U^3 * D^0) + (((2 / 21):ℝ) * X^0) * (U^2 * D^2)))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 3).mul (hd.pow 1)).const_mul (((1 / 9):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx2_6 (u x : V) : moment2 2 6 u x =
    (fun U X D : ℝ => ((((1 / 63):ℝ) * X^3) * (U^1 * D^0) + (((2 / 21):ℝ) * X^2) * (U^0 * D^2))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 2 6 u x = moment2 6 2 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx6_2,dotProduct_comm x u]
  ring

lemma mx5_3 (u x : V) : moment2 5 3 u x =
    (fun U X D : ℝ => ((((1 / 21):ℝ) * X^1) * (U^2 * D^1) + (((4 / 63):ℝ) * X^0) * (U^1 * D^3))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 5 2 u x (fun U X D : ℝ => ((((1 / 63):ℝ) * X^1) * (U^3 * D^0) + (((2 / 21):ℝ) * X^0) * (U^2 * D^2))) (fun v => mx6_2 v x) (fun U X D : ℝ => ((((1 / 21):ℝ) * X^1) * (U^2 * D^1) + (((4 / 63):ℝ) * X^0) * (U^1 * D^3)))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 3).mul (hd.pow 0)).const_mul (((1 / 63):ℝ) * X^1)).add (((hu.pow 2).mul (hd.pow 2)).const_mul (((2 / 21):ℝ) * X^0))
  convert hh using 1
  norm_num; ring

lemma mx3_5 (u x : V) : moment2 3 5 u x =
    (fun U X D : ℝ => ((((1 / 21):ℝ) * X^2) * (U^1 * D^1) + (((4 / 63):ℝ) * X^1) * (U^0 * D^3))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 3 5 u x = moment2 5 3 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx5_3,dotProduct_comm x u]
  ring

lemma mx4_4 (u x : V) : moment2 4 4 u x =
    (fun U X D : ℝ => ((((1 / 105):ℝ) * X^2) * (U^2 * D^0) + ((((8 / 105):ℝ) * X^1) * (U^1 * D^2) + (((8 / 315):ℝ) * X^0) * (U^0 * D^4)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 4 3 u x (fun U X D : ℝ => ((((1 / 21):ℝ) * X^1) * (U^2 * D^1) + (((4 / 63):ℝ) * X^0) * (U^1 * D^3))) (fun v => mx5_3 v x) (fun U X D : ℝ => ((((1 / 105):ℝ) * X^2) * (U^2 * D^0) + ((((8 / 105):ℝ) * X^1) * (U^1 * D^2) + (((8 / 315):ℝ) * X^0) * (U^0 * D^4))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 2).mul (hd.pow 1)).const_mul (((1 / 21):ℝ) * X^1)).add (((hu.pow 1).mul (hd.pow 3)).const_mul (((4 / 63):ℝ) * X^0))
  convert hh using 1
  norm_num; ring

lemma mx0_8 (u x : V) : moment2 0 8 u x =
    (fun U X D : ℝ => (((1 / 9):ℝ) * X^4) * (U^0 * D^0)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  simp only [moment2,pow_zero,one_mul,sphere4]
  ring

lemma mx10_0 (u x : V) : moment2 10 0 u x =
    (fun U X D : ℝ => (((1 / 11):ℝ) * X^0) * (U^5 * D^0)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  simp only [moment2,pow_zero,mul_one,sphere5]
  ring

lemma mx9_1 (u x : V) : moment2 9 1 u x =
    (fun U X D : ℝ => (((1 / 11):ℝ) * X^0) * (U^4 * D^1)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 9 0 u x (fun U X D : ℝ => (((1 / 11):ℝ) * X^0) * (U^5 * D^0)) (fun v => mx10_0 v x) (fun U X D : ℝ => (((1 / 11):ℝ) * X^0) * (U^4 * D^1))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 5).mul (hd.pow 0)).const_mul (((1 / 11):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx1_9 (u x : V) : moment2 1 9 u x =
    (fun U X D : ℝ => (((1 / 11):ℝ) * X^4) * (U^0 * D^1)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 1 9 u x = moment2 9 1 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx9_1,dotProduct_comm x u]
  ring

lemma mx8_2 (u x : V) : moment2 8 2 u x =
    (fun U X D : ℝ => ((((1 / 99):ℝ) * X^1) * (U^4 * D^0) + (((8 / 99):ℝ) * X^0) * (U^3 * D^2))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 8 1 u x (fun U X D : ℝ => (((1 / 11):ℝ) * X^0) * (U^4 * D^1)) (fun v => mx9_1 v x) (fun U X D : ℝ => ((((1 / 99):ℝ) * X^1) * (U^4 * D^0) + (((8 / 99):ℝ) * X^0) * (U^3 * D^2)))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 4).mul (hd.pow 1)).const_mul (((1 / 11):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx2_8 (u x : V) : moment2 2 8 u x =
    (fun U X D : ℝ => ((((1 / 99):ℝ) * X^4) * (U^1 * D^0) + (((8 / 99):ℝ) * X^3) * (U^0 * D^2))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 2 8 u x = moment2 8 2 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx8_2,dotProduct_comm x u]
  ring

lemma mx7_3 (u x : V) : moment2 7 3 u x =
    (fun U X D : ℝ => ((((1 / 33):ℝ) * X^1) * (U^3 * D^1) + (((2 / 33):ℝ) * X^0) * (U^2 * D^3))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 7 2 u x (fun U X D : ℝ => ((((1 / 99):ℝ) * X^1) * (U^4 * D^0) + (((8 / 99):ℝ) * X^0) * (U^3 * D^2))) (fun v => mx8_2 v x) (fun U X D : ℝ => ((((1 / 33):ℝ) * X^1) * (U^3 * D^1) + (((2 / 33):ℝ) * X^0) * (U^2 * D^3)))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 4).mul (hd.pow 0)).const_mul (((1 / 99):ℝ) * X^1)).add (((hu.pow 3).mul (hd.pow 2)).const_mul (((8 / 99):ℝ) * X^0))
  convert hh using 1
  norm_num; ring

lemma mx3_7 (u x : V) : moment2 3 7 u x =
    (fun U X D : ℝ => ((((1 / 33):ℝ) * X^3) * (U^1 * D^1) + (((2 / 33):ℝ) * X^2) * (U^0 * D^3))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 3 7 u x = moment2 7 3 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx7_3,dotProduct_comm x u]
  ring

lemma mx6_4 (u x : V) : moment2 6 4 u x =
    (fun U X D : ℝ => ((((1 / 231):ℝ) * X^2) * (U^3 * D^0) + ((((4 / 77):ℝ) * X^1) * (U^2 * D^2) + (((8 / 231):ℝ) * X^0) * (U^1 * D^4)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 6 3 u x (fun U X D : ℝ => ((((1 / 33):ℝ) * X^1) * (U^3 * D^1) + (((2 / 33):ℝ) * X^0) * (U^2 * D^3))) (fun v => mx7_3 v x) (fun U X D : ℝ => ((((1 / 231):ℝ) * X^2) * (U^3 * D^0) + ((((4 / 77):ℝ) * X^1) * (U^2 * D^2) + (((8 / 231):ℝ) * X^0) * (U^1 * D^4))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 3).mul (hd.pow 1)).const_mul (((1 / 33):ℝ) * X^1)).add (((hu.pow 2).mul (hd.pow 3)).const_mul (((2 / 33):ℝ) * X^0))
  convert hh using 1
  norm_num; ring

lemma mx4_6 (u x : V) : moment2 4 6 u x =
    (fun U X D : ℝ => ((((1 / 231):ℝ) * X^3) * (U^2 * D^0) + ((((4 / 77):ℝ) * X^2) * (U^1 * D^2) + (((8 / 231):ℝ) * X^1) * (U^0 * D^4)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 4 6 u x = moment2 6 4 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx6_4,dotProduct_comm x u]
  ring

lemma mx5_5 (u x : V) : moment2 5 5 u x =
    (fun U X D : ℝ => ((((5 / 231):ℝ) * X^2) * (U^2 * D^1) + ((((40 / 693):ℝ) * X^1) * (U^1 * D^3) + (((8 / 693):ℝ) * X^0) * (U^0 * D^5)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 5 4 u x (fun U X D : ℝ => ((((1 / 231):ℝ) * X^2) * (U^3 * D^0) + ((((4 / 77):ℝ) * X^1) * (U^2 * D^2) + (((8 / 231):ℝ) * X^0) * (U^1 * D^4)))) (fun v => mx6_4 v x) (fun U X D : ℝ => ((((5 / 231):ℝ) * X^2) * (U^2 * D^1) + ((((40 / 693):ℝ) * X^1) * (U^1 * D^3) + (((8 / 693):ℝ) * X^0) * (U^0 * D^5))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 3).mul (hd.pow 0)).const_mul (((1 / 231):ℝ) * X^2)).add ((((hu.pow 2).mul (hd.pow 2)).const_mul (((4 / 77):ℝ) * X^1)).add (((hu.pow 1).mul (hd.pow 4)).const_mul (((8 / 231):ℝ) * X^0)))
  convert hh using 1
  norm_num; ring

lemma mx0_10 (u x : V) : moment2 0 10 u x =
    (fun U X D : ℝ => (((1 / 11):ℝ) * X^5) * (U^0 * D^0)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  simp only [moment2,pow_zero,one_mul,sphere5]
  ring

lemma mx12_0 (u x : V) : moment2 12 0 u x =
    (fun U X D : ℝ => (((1 / 13):ℝ) * X^0) * (U^6 * D^0)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  simp only [moment2,pow_zero,mul_one,sphere6]
  ring

lemma mx11_1 (u x : V) : moment2 11 1 u x =
    (fun U X D : ℝ => (((1 / 13):ℝ) * X^0) * (U^5 * D^1)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 11 0 u x (fun U X D : ℝ => (((1 / 13):ℝ) * X^0) * (U^6 * D^0)) (fun v => mx12_0 v x) (fun U X D : ℝ => (((1 / 13):ℝ) * X^0) * (U^5 * D^1))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 6).mul (hd.pow 0)).const_mul (((1 / 13):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx10_2 (u x : V) : moment2 10 2 u x =
    (fun U X D : ℝ => ((((1 / 143):ℝ) * X^1) * (U^5 * D^0) + (((10 / 143):ℝ) * X^0) * (U^4 * D^2))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 10 1 u x (fun U X D : ℝ => (((1 / 13):ℝ) * X^0) * (U^5 * D^1)) (fun v => mx11_1 v x) (fun U X D : ℝ => ((((1 / 143):ℝ) * X^1) * (U^5 * D^0) + (((10 / 143):ℝ) * X^0) * (U^4 * D^2)))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 5).mul (hd.pow 1)).const_mul (((1 / 13):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx2_10 (u x : V) : moment2 2 10 u x =
    (fun U X D : ℝ => ((((1 / 143):ℝ) * X^5) * (U^1 * D^0) + (((10 / 143):ℝ) * X^4) * (U^0 * D^2))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 2 10 u x = moment2 10 2 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx10_2,dotProduct_comm x u]
  ring

lemma mx9_3 (u x : V) : moment2 9 3 u x =
    (fun U X D : ℝ => ((((3 / 143):ℝ) * X^1) * (U^4 * D^1) + (((8 / 143):ℝ) * X^0) * (U^3 * D^3))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 9 2 u x (fun U X D : ℝ => ((((1 / 143):ℝ) * X^1) * (U^5 * D^0) + (((10 / 143):ℝ) * X^0) * (U^4 * D^2))) (fun v => mx10_2 v x) (fun U X D : ℝ => ((((3 / 143):ℝ) * X^1) * (U^4 * D^1) + (((8 / 143):ℝ) * X^0) * (U^3 * D^3)))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 5).mul (hd.pow 0)).const_mul (((1 / 143):ℝ) * X^1)).add (((hu.pow 4).mul (hd.pow 2)).const_mul (((10 / 143):ℝ) * X^0))
  convert hh using 1
  norm_num; ring

lemma mx3_9 (u x : V) : moment2 3 9 u x =
    (fun U X D : ℝ => ((((3 / 143):ℝ) * X^4) * (U^1 * D^1) + (((8 / 143):ℝ) * X^3) * (U^0 * D^3))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 3 9 u x = moment2 9 3 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx9_3,dotProduct_comm x u]
  ring

lemma mx8_4 (u x : V) : moment2 8 4 u x =
    (fun U X D : ℝ => ((((1 / 429):ℝ) * X^2) * (U^4 * D^0) + ((((16 / 429):ℝ) * X^1) * (U^3 * D^2) + (((16 / 429):ℝ) * X^0) * (U^2 * D^4)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 8 3 u x (fun U X D : ℝ => ((((3 / 143):ℝ) * X^1) * (U^4 * D^1) + (((8 / 143):ℝ) * X^0) * (U^3 * D^3))) (fun v => mx9_3 v x) (fun U X D : ℝ => ((((1 / 429):ℝ) * X^2) * (U^4 * D^0) + ((((16 / 429):ℝ) * X^1) * (U^3 * D^2) + (((16 / 429):ℝ) * X^0) * (U^2 * D^4))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 4).mul (hd.pow 1)).const_mul (((3 / 143):ℝ) * X^1)).add (((hu.pow 3).mul (hd.pow 3)).const_mul (((8 / 143):ℝ) * X^0))
  convert hh using 1
  norm_num; ring

lemma mx4_8 (u x : V) : moment2 4 8 u x =
    (fun U X D : ℝ => ((((1 / 429):ℝ) * X^4) * (U^2 * D^0) + ((((16 / 429):ℝ) * X^3) * (U^1 * D^2) + (((16 / 429):ℝ) * X^2) * (U^0 * D^4)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 4 8 u x = moment2 8 4 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx8_4,dotProduct_comm x u]
  ring

lemma mx7_5 (u x : V) : moment2 7 5 u x =
    (fun U X D : ℝ => ((((5 / 429):ℝ) * X^2) * (U^3 * D^1) + ((((20 / 429):ℝ) * X^1) * (U^2 * D^3) + (((8 / 429):ℝ) * X^0) * (U^1 * D^5)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 7 4 u x (fun U X D : ℝ => ((((1 / 429):ℝ) * X^2) * (U^4 * D^0) + ((((16 / 429):ℝ) * X^1) * (U^3 * D^2) + (((16 / 429):ℝ) * X^0) * (U^2 * D^4)))) (fun v => mx8_4 v x) (fun U X D : ℝ => ((((5 / 429):ℝ) * X^2) * (U^3 * D^1) + ((((20 / 429):ℝ) * X^1) * (U^2 * D^3) + (((8 / 429):ℝ) * X^0) * (U^1 * D^5))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 4).mul (hd.pow 0)).const_mul (((1 / 429):ℝ) * X^2)).add ((((hu.pow 3).mul (hd.pow 2)).const_mul (((16 / 429):ℝ) * X^1)).add (((hu.pow 2).mul (hd.pow 4)).const_mul (((16 / 429):ℝ) * X^0)))
  convert hh using 1
  norm_num; ring

lemma mx5_7 (u x : V) : moment2 5 7 u x =
    (fun U X D : ℝ => ((((5 / 429):ℝ) * X^3) * (U^2 * D^1) + ((((20 / 429):ℝ) * X^2) * (U^1 * D^3) + (((8 / 429):ℝ) * X^1) * (U^0 * D^5)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 5 7 u x = moment2 7 5 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx7_5,dotProduct_comm x u]
  ring

lemma mx6_6 (u x : V) : moment2 6 6 u x =
    (fun U X D : ℝ => (((((5 / 3003):ℝ) * X^3) * (U^3 * D^0) + (((30 / 1001):ℝ) * X^2) * (U^2 * D^2)) + ((((40 / 1001):ℝ) * X^1) * (U^1 * D^4) + (((16 / 3003):ℝ) * X^0) * (U^0 * D^6)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 6 5 u x (fun U X D : ℝ => ((((5 / 429):ℝ) * X^2) * (U^3 * D^1) + ((((20 / 429):ℝ) * X^1) * (U^2 * D^3) + (((8 / 429):ℝ) * X^0) * (U^1 * D^5)))) (fun v => mx7_5 v x) (fun U X D : ℝ => (((((5 / 3003):ℝ) * X^3) * (U^3 * D^0) + (((30 / 1001):ℝ) * X^2) * (U^2 * D^2)) + ((((40 / 1001):ℝ) * X^1) * (U^1 * D^4) + (((16 / 3003):ℝ) * X^0) * (U^0 * D^6))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 3).mul (hd.pow 1)).const_mul (((5 / 429):ℝ) * X^2)).add ((((hu.pow 2).mul (hd.pow 3)).const_mul (((20 / 429):ℝ) * X^1)).add (((hu.pow 1).mul (hd.pow 5)).const_mul (((8 / 429):ℝ) * X^0)))
  convert hh using 1
  norm_num; ring

lemma mx14_0 (u x : V) : moment2 14 0 u x =
    (fun U X D : ℝ => (((1 / 15):ℝ) * X^0) * (U^7 * D^0)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  simp only [moment2,pow_zero,mul_one,sphere7]
  ring

lemma mx13_1 (u x : V) : moment2 13 1 u x =
    (fun U X D : ℝ => (((1 / 15):ℝ) * X^0) * (U^6 * D^1)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 13 0 u x (fun U X D : ℝ => (((1 / 15):ℝ) * X^0) * (U^7 * D^0)) (fun v => mx14_0 v x) (fun U X D : ℝ => (((1 / 15):ℝ) * X^0) * (U^6 * D^1))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 7).mul (hd.pow 0)).const_mul (((1 / 15):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx12_2 (u x : V) : moment2 12 2 u x =
    (fun U X D : ℝ => ((((1 / 195):ℝ) * X^1) * (U^6 * D^0) + (((4 / 65):ℝ) * X^0) * (U^5 * D^2))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 12 1 u x (fun U X D : ℝ => (((1 / 15):ℝ) * X^0) * (U^6 * D^1)) (fun v => mx13_1 v x) (fun U X D : ℝ => ((((1 / 195):ℝ) * X^1) * (U^6 * D^0) + (((4 / 65):ℝ) * X^0) * (U^5 * D^2)))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 6).mul (hd.pow 1)).const_mul (((1 / 15):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx11_3 (u x : V) : moment2 11 3 u x =
    (fun U X D : ℝ => ((((1 / 65):ℝ) * X^1) * (U^5 * D^1) + (((2 / 39):ℝ) * X^0) * (U^4 * D^3))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 11 2 u x (fun U X D : ℝ => ((((1 / 195):ℝ) * X^1) * (U^6 * D^0) + (((4 / 65):ℝ) * X^0) * (U^5 * D^2))) (fun v => mx12_2 v x) (fun U X D : ℝ => ((((1 / 65):ℝ) * X^1) * (U^5 * D^1) + (((2 / 39):ℝ) * X^0) * (U^4 * D^3)))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 6).mul (hd.pow 0)).const_mul (((1 / 195):ℝ) * X^1)).add (((hu.pow 5).mul (hd.pow 2)).const_mul (((4 / 65):ℝ) * X^0))
  convert hh using 1
  norm_num; ring

lemma mx10_4 (u x : V) : moment2 10 4 u x =
    (fun U X D : ℝ => ((((1 / 715):ℝ) * X^2) * (U^5 * D^0) + ((((4 / 143):ℝ) * X^1) * (U^4 * D^2) + (((16 / 429):ℝ) * X^0) * (U^3 * D^4)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 10 3 u x (fun U X D : ℝ => ((((1 / 65):ℝ) * X^1) * (U^5 * D^1) + (((2 / 39):ℝ) * X^0) * (U^4 * D^3))) (fun v => mx11_3 v x) (fun U X D : ℝ => ((((1 / 715):ℝ) * X^2) * (U^5 * D^0) + ((((4 / 143):ℝ) * X^1) * (U^4 * D^2) + (((16 / 429):ℝ) * X^0) * (U^3 * D^4))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 5).mul (hd.pow 1)).const_mul (((1 / 65):ℝ) * X^1)).add (((hu.pow 4).mul (hd.pow 3)).const_mul (((2 / 39):ℝ) * X^0))
  convert hh using 1
  norm_num; ring

lemma mx4_10 (u x : V) : moment2 4 10 u x =
    (fun U X D : ℝ => ((((1 / 715):ℝ) * X^5) * (U^2 * D^0) + ((((4 / 143):ℝ) * X^4) * (U^1 * D^2) + (((16 / 429):ℝ) * X^3) * (U^0 * D^4)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 4 10 u x = moment2 10 4 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx10_4,dotProduct_comm x u]
  ring

lemma mx9_5 (u x : V) : moment2 9 5 u x =
    (fun U X D : ℝ => ((((1 / 143):ℝ) * X^2) * (U^4 * D^1) + ((((16 / 429):ℝ) * X^1) * (U^3 * D^3) + (((16 / 715):ℝ) * X^0) * (U^2 * D^5)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 9 4 u x (fun U X D : ℝ => ((((1 / 715):ℝ) * X^2) * (U^5 * D^0) + ((((4 / 143):ℝ) * X^1) * (U^4 * D^2) + (((16 / 429):ℝ) * X^0) * (U^3 * D^4)))) (fun v => mx10_4 v x) (fun U X D : ℝ => ((((1 / 143):ℝ) * X^2) * (U^4 * D^1) + ((((16 / 429):ℝ) * X^1) * (U^3 * D^3) + (((16 / 715):ℝ) * X^0) * (U^2 * D^5))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 5).mul (hd.pow 0)).const_mul (((1 / 715):ℝ) * X^2)).add ((((hu.pow 4).mul (hd.pow 2)).const_mul (((4 / 143):ℝ) * X^1)).add (((hu.pow 3).mul (hd.pow 4)).const_mul (((16 / 429):ℝ) * X^0)))
  convert hh using 1
  norm_num; ring

lemma mx5_9 (u x : V) : moment2 5 9 u x =
    (fun U X D : ℝ => ((((1 / 143):ℝ) * X^4) * (U^2 * D^1) + ((((16 / 429):ℝ) * X^3) * (U^1 * D^3) + (((16 / 715):ℝ) * X^2) * (U^0 * D^5)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 5 9 u x = moment2 9 5 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx9_5,dotProduct_comm x u]
  ring

lemma mx8_6 (u x : V) : moment2 8 6 u x =
    (fun U X D : ℝ => (((((1 / 1287):ℝ) * X^3) * (U^4 * D^0) + (((8 / 429):ℝ) * X^2) * (U^3 * D^2)) + ((((16 / 429):ℝ) * X^1) * (U^2 * D^4) + (((64 / 6435):ℝ) * X^0) * (U^1 * D^6)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 8 5 u x (fun U X D : ℝ => ((((1 / 143):ℝ) * X^2) * (U^4 * D^1) + ((((16 / 429):ℝ) * X^1) * (U^3 * D^3) + (((16 / 715):ℝ) * X^0) * (U^2 * D^5)))) (fun v => mx9_5 v x) (fun U X D : ℝ => (((((1 / 1287):ℝ) * X^3) * (U^4 * D^0) + (((8 / 429):ℝ) * X^2) * (U^3 * D^2)) + ((((16 / 429):ℝ) * X^1) * (U^2 * D^4) + (((64 / 6435):ℝ) * X^0) * (U^1 * D^6))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 4).mul (hd.pow 1)).const_mul (((1 / 143):ℝ) * X^2)).add ((((hu.pow 3).mul (hd.pow 3)).const_mul (((16 / 429):ℝ) * X^1)).add (((hu.pow 2).mul (hd.pow 5)).const_mul (((16 / 715):ℝ) * X^0)))
  convert hh using 1
  norm_num; ring

lemma mx6_8 (u x : V) : moment2 6 8 u x =
    (fun U X D : ℝ => (((((1 / 1287):ℝ) * X^4) * (U^3 * D^0) + (((8 / 429):ℝ) * X^3) * (U^2 * D^2)) + ((((16 / 429):ℝ) * X^2) * (U^1 * D^4) + (((64 / 6435):ℝ) * X^1) * (U^0 * D^6)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 6 8 u x = moment2 8 6 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx8_6,dotProduct_comm x u]
  ring

lemma mx7_7 (u x : V) : moment2 7 7 u x =
    (fun U X D : ℝ => (((((7 / 1287):ℝ) * X^3) * (U^3 * D^1) + (((14 / 429):ℝ) * X^2) * (U^2 * D^3)) + ((((56 / 2145):ℝ) * X^1) * (U^1 * D^5) + (((16 / 6435):ℝ) * X^0) * (U^0 * D^7)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 7 6 u x (fun U X D : ℝ => (((((1 / 1287):ℝ) * X^3) * (U^4 * D^0) + (((8 / 429):ℝ) * X^2) * (U^3 * D^2)) + ((((16 / 429):ℝ) * X^1) * (U^2 * D^4) + (((64 / 6435):ℝ) * X^0) * (U^1 * D^6)))) (fun v => mx8_6 v x) (fun U X D : ℝ => (((((7 / 1287):ℝ) * X^3) * (U^3 * D^1) + (((14 / 429):ℝ) * X^2) * (U^2 * D^3)) + ((((56 / 2145):ℝ) * X^1) * (U^1 * D^5) + (((16 / 6435):ℝ) * X^0) * (U^0 * D^7))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((((hu.pow 4).mul (hd.pow 0)).const_mul (((1 / 1287):ℝ) * X^3)).add (((hu.pow 3).mul (hd.pow 2)).const_mul (((8 / 429):ℝ) * X^2))).add ((((hu.pow 2).mul (hd.pow 4)).const_mul (((16 / 429):ℝ) * X^1)).add (((hu.pow 1).mul (hd.pow 6)).const_mul (((64 / 6435):ℝ) * X^0)))
  convert hh using 1
  norm_num; ring

end ConvexDecic310.Plane
