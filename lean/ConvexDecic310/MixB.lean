module
public import ConvexDecic310.Deriv
public import ConvexDecic310.SphereB

@[expose] public section
open Finset MvPolynomial
noncomputable section
namespace ConvexDecic310.Plane
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option linter.unusedVariables false

lemma mx16_0 (u x : V) : moment2 16 0 u x =
    (fun U X D : ℝ => (((1 / 17):ℝ) * X^0) * (U^8 * D^0)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  simp only [moment2,pow_zero,mul_one,sphere8]
  ring

lemma mx15_1 (u x : V) : moment2 15 1 u x =
    (fun U X D : ℝ => (((1 / 17):ℝ) * X^0) * (U^7 * D^1)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 15 0 u x (fun U X D : ℝ => (((1 / 17):ℝ) * X^0) * (U^8 * D^0)) (fun v => mx16_0 v x) (fun U X D : ℝ => (((1 / 17):ℝ) * X^0) * (U^7 * D^1))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 8).mul (hd.pow 0)).const_mul (((1 / 17):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx14_2 (u x : V) : moment2 14 2 u x =
    (fun U X D : ℝ => ((((1 / 255):ℝ) * X^1) * (U^7 * D^0) + (((14 / 255):ℝ) * X^0) * (U^6 * D^2))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 14 1 u x (fun U X D : ℝ => (((1 / 17):ℝ) * X^0) * (U^7 * D^1)) (fun v => mx15_1 v x) (fun U X D : ℝ => ((((1 / 255):ℝ) * X^1) * (U^7 * D^0) + (((14 / 255):ℝ) * X^0) * (U^6 * D^2)))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 7).mul (hd.pow 1)).const_mul (((1 / 17):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx13_3 (u x : V) : moment2 13 3 u x =
    (fun U X D : ℝ => ((((1 / 85):ℝ) * X^1) * (U^6 * D^1) + (((4 / 85):ℝ) * X^0) * (U^5 * D^3))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 13 2 u x (fun U X D : ℝ => ((((1 / 255):ℝ) * X^1) * (U^7 * D^0) + (((14 / 255):ℝ) * X^0) * (U^6 * D^2))) (fun v => mx14_2 v x) (fun U X D : ℝ => ((((1 / 85):ℝ) * X^1) * (U^6 * D^1) + (((4 / 85):ℝ) * X^0) * (U^5 * D^3)))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 7).mul (hd.pow 0)).const_mul (((1 / 255):ℝ) * X^1)).add (((hu.pow 6).mul (hd.pow 2)).const_mul (((14 / 255):ℝ) * X^0))
  convert hh using 1
  norm_num; ring

lemma mx12_4 (u x : V) : moment2 12 4 u x =
    (fun U X D : ℝ => ((((1 / 1105):ℝ) * X^2) * (U^6 * D^0) + ((((24 / 1105):ℝ) * X^1) * (U^5 * D^2) + (((8 / 221):ℝ) * X^0) * (U^4 * D^4)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 12 3 u x (fun U X D : ℝ => ((((1 / 85):ℝ) * X^1) * (U^6 * D^1) + (((4 / 85):ℝ) * X^0) * (U^5 * D^3))) (fun v => mx13_3 v x) (fun U X D : ℝ => ((((1 / 1105):ℝ) * X^2) * (U^6 * D^0) + ((((24 / 1105):ℝ) * X^1) * (U^5 * D^2) + (((8 / 221):ℝ) * X^0) * (U^4 * D^4))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 6).mul (hd.pow 1)).const_mul (((1 / 85):ℝ) * X^1)).add (((hu.pow 5).mul (hd.pow 3)).const_mul (((4 / 85):ℝ) * X^0))
  convert hh using 1
  norm_num; ring

lemma mx11_5 (u x : V) : moment2 11 5 u x =
    (fun U X D : ℝ => ((((1 / 221):ℝ) * X^2) * (U^5 * D^1) + ((((20 / 663):ℝ) * X^1) * (U^4 * D^3) + (((16 / 663):ℝ) * X^0) * (U^3 * D^5)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 11 4 u x (fun U X D : ℝ => ((((1 / 1105):ℝ) * X^2) * (U^6 * D^0) + ((((24 / 1105):ℝ) * X^1) * (U^5 * D^2) + (((8 / 221):ℝ) * X^0) * (U^4 * D^4)))) (fun v => mx12_4 v x) (fun U X D : ℝ => ((((1 / 221):ℝ) * X^2) * (U^5 * D^1) + ((((20 / 663):ℝ) * X^1) * (U^4 * D^3) + (((16 / 663):ℝ) * X^0) * (U^3 * D^5))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 6).mul (hd.pow 0)).const_mul (((1 / 1105):ℝ) * X^2)).add ((((hu.pow 5).mul (hd.pow 2)).const_mul (((24 / 1105):ℝ) * X^1)).add (((hu.pow 4).mul (hd.pow 4)).const_mul (((8 / 221):ℝ) * X^0)))
  convert hh using 1
  norm_num; ring

lemma mx10_6 (u x : V) : moment2 10 6 u x =
    (fun U X D : ℝ => (((((1 / 2431):ℝ) * X^3) * (U^5 * D^0) + (((30 / 2431):ℝ) * X^2) * (U^4 * D^2)) + ((((80 / 2431):ℝ) * X^1) * (U^3 * D^4) + (((32 / 2431):ℝ) * X^0) * (U^2 * D^6)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 10 5 u x (fun U X D : ℝ => ((((1 / 221):ℝ) * X^2) * (U^5 * D^1) + ((((20 / 663):ℝ) * X^1) * (U^4 * D^3) + (((16 / 663):ℝ) * X^0) * (U^3 * D^5)))) (fun v => mx11_5 v x) (fun U X D : ℝ => (((((1 / 2431):ℝ) * X^3) * (U^5 * D^0) + (((30 / 2431):ℝ) * X^2) * (U^4 * D^2)) + ((((80 / 2431):ℝ) * X^1) * (U^3 * D^4) + (((32 / 2431):ℝ) * X^0) * (U^2 * D^6))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 5).mul (hd.pow 1)).const_mul (((1 / 221):ℝ) * X^2)).add ((((hu.pow 4).mul (hd.pow 3)).const_mul (((20 / 663):ℝ) * X^1)).add (((hu.pow 3).mul (hd.pow 5)).const_mul (((16 / 663):ℝ) * X^0)))
  convert hh using 1
  norm_num; ring

lemma mx6_10 (u x : V) : moment2 6 10 u x =
    (fun U X D : ℝ => (((((1 / 2431):ℝ) * X^5) * (U^3 * D^0) + (((30 / 2431):ℝ) * X^4) * (U^2 * D^2)) + ((((80 / 2431):ℝ) * X^3) * (U^1 * D^4) + (((32 / 2431):ℝ) * X^2) * (U^0 * D^6)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 6 10 u x = moment2 10 6 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx10_6,dotProduct_comm x u]
  ring

lemma mx9_7 (u x : V) : moment2 9 7 u x =
    (fun U X D : ℝ => (((((7 / 2431):ℝ) * X^3) * (U^4 * D^1) + (((56 / 2431):ℝ) * X^2) * (U^3 * D^3)) + ((((336 / 12155):ℝ) * X^1) * (U^2 * D^5) + (((64 / 12155):ℝ) * X^0) * (U^1 * D^7)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 9 6 u x (fun U X D : ℝ => (((((1 / 2431):ℝ) * X^3) * (U^5 * D^0) + (((30 / 2431):ℝ) * X^2) * (U^4 * D^2)) + ((((80 / 2431):ℝ) * X^1) * (U^3 * D^4) + (((32 / 2431):ℝ) * X^0) * (U^2 * D^6)))) (fun v => mx10_6 v x) (fun U X D : ℝ => (((((7 / 2431):ℝ) * X^3) * (U^4 * D^1) + (((56 / 2431):ℝ) * X^2) * (U^3 * D^3)) + ((((336 / 12155):ℝ) * X^1) * (U^2 * D^5) + (((64 / 12155):ℝ) * X^0) * (U^1 * D^7))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((((hu.pow 5).mul (hd.pow 0)).const_mul (((1 / 2431):ℝ) * X^3)).add (((hu.pow 4).mul (hd.pow 2)).const_mul (((30 / 2431):ℝ) * X^2))).add ((((hu.pow 3).mul (hd.pow 4)).const_mul (((80 / 2431):ℝ) * X^1)).add (((hu.pow 2).mul (hd.pow 6)).const_mul (((32 / 2431):ℝ) * X^0)))
  convert hh using 1
  norm_num; ring

lemma mx7_9 (u x : V) : moment2 7 9 u x =
    (fun U X D : ℝ => (((((7 / 2431):ℝ) * X^4) * (U^3 * D^1) + (((56 / 2431):ℝ) * X^3) * (U^2 * D^3)) + ((((336 / 12155):ℝ) * X^2) * (U^1 * D^5) + (((64 / 12155):ℝ) * X^1) * (U^0 * D^7)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 7 9 u x = moment2 9 7 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx9_7,dotProduct_comm x u]
  ring

lemma mx8_8 (u x : V) : moment2 8 8 u x =
    (fun U X D : ℝ => (((((7 / 21879):ℝ) * X^4) * (U^4 * D^0) + (((224 / 21879):ℝ) * X^3) * (U^3 * D^2)) + ((((224 / 7293):ℝ) * X^2) * (U^2 * D^4) + ((((1792 / 109395):ℝ) * X^1) * (U^1 * D^6) + (((128 / 109395):ℝ) * X^0) * (U^0 * D^8))))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 8 7 u x (fun U X D : ℝ => (((((7 / 2431):ℝ) * X^3) * (U^4 * D^1) + (((56 / 2431):ℝ) * X^2) * (U^3 * D^3)) + ((((336 / 12155):ℝ) * X^1) * (U^2 * D^5) + (((64 / 12155):ℝ) * X^0) * (U^1 * D^7)))) (fun v => mx9_7 v x) (fun U X D : ℝ => (((((7 / 21879):ℝ) * X^4) * (U^4 * D^0) + (((224 / 21879):ℝ) * X^3) * (U^3 * D^2)) + ((((224 / 7293):ℝ) * X^2) * (U^2 * D^4) + ((((1792 / 109395):ℝ) * X^1) * (U^1 * D^6) + (((128 / 109395):ℝ) * X^0) * (U^0 * D^8)))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((((hu.pow 4).mul (hd.pow 1)).const_mul (((7 / 2431):ℝ) * X^3)).add (((hu.pow 3).mul (hd.pow 3)).const_mul (((56 / 2431):ℝ) * X^2))).add ((((hu.pow 2).mul (hd.pow 5)).const_mul (((336 / 12155):ℝ) * X^1)).add (((hu.pow 1).mul (hd.pow 7)).const_mul (((64 / 12155):ℝ) * X^0)))
  convert hh using 1
  norm_num; ring

lemma mx18_0 (u x : V) : moment2 18 0 u x =
    (fun U X D : ℝ => (((1 / 19):ℝ) * X^0) * (U^9 * D^0)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  simp only [moment2,pow_zero,mul_one,sphere9]
  ring

lemma mx17_1 (u x : V) : moment2 17 1 u x =
    (fun U X D : ℝ => (((1 / 19):ℝ) * X^0) * (U^8 * D^1)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 17 0 u x (fun U X D : ℝ => (((1 / 19):ℝ) * X^0) * (U^9 * D^0)) (fun v => mx18_0 v x) (fun U X D : ℝ => (((1 / 19):ℝ) * X^0) * (U^8 * D^1))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 9).mul (hd.pow 0)).const_mul (((1 / 19):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx16_2 (u x : V) : moment2 16 2 u x =
    (fun U X D : ℝ => ((((1 / 323):ℝ) * X^1) * (U^8 * D^0) + (((16 / 323):ℝ) * X^0) * (U^7 * D^2))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 16 1 u x (fun U X D : ℝ => (((1 / 19):ℝ) * X^0) * (U^8 * D^1)) (fun v => mx17_1 v x) (fun U X D : ℝ => ((((1 / 323):ℝ) * X^1) * (U^8 * D^0) + (((16 / 323):ℝ) * X^0) * (U^7 * D^2)))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 8).mul (hd.pow 1)).const_mul (((1 / 19):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx15_3 (u x : V) : moment2 15 3 u x =
    (fun U X D : ℝ => ((((3 / 323):ℝ) * X^1) * (U^7 * D^1) + (((14 / 323):ℝ) * X^0) * (U^6 * D^3))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 15 2 u x (fun U X D : ℝ => ((((1 / 323):ℝ) * X^1) * (U^8 * D^0) + (((16 / 323):ℝ) * X^0) * (U^7 * D^2))) (fun v => mx16_2 v x) (fun U X D : ℝ => ((((3 / 323):ℝ) * X^1) * (U^7 * D^1) + (((14 / 323):ℝ) * X^0) * (U^6 * D^3)))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 8).mul (hd.pow 0)).const_mul (((1 / 323):ℝ) * X^1)).add (((hu.pow 7).mul (hd.pow 2)).const_mul (((16 / 323):ℝ) * X^0))
  convert hh using 1
  norm_num; ring

lemma mx14_4 (u x : V) : moment2 14 4 u x =
    (fun U X D : ℝ => ((((1 / 1615):ℝ) * X^2) * (U^7 * D^0) + ((((28 / 1615):ℝ) * X^1) * (U^6 * D^2) + (((56 / 1615):ℝ) * X^0) * (U^5 * D^4)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 14 3 u x (fun U X D : ℝ => ((((3 / 323):ℝ) * X^1) * (U^7 * D^1) + (((14 / 323):ℝ) * X^0) * (U^6 * D^3))) (fun v => mx15_3 v x) (fun U X D : ℝ => ((((1 / 1615):ℝ) * X^2) * (U^7 * D^0) + ((((28 / 1615):ℝ) * X^1) * (U^6 * D^2) + (((56 / 1615):ℝ) * X^0) * (U^5 * D^4))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 7).mul (hd.pow 1)).const_mul (((3 / 323):ℝ) * X^1)).add (((hu.pow 6).mul (hd.pow 3)).const_mul (((14 / 323):ℝ) * X^0))
  convert hh using 1
  norm_num; ring

lemma mx13_5 (u x : V) : moment2 13 5 u x =
    (fun U X D : ℝ => ((((1 / 323):ℝ) * X^2) * (U^6 * D^1) + ((((8 / 323):ℝ) * X^1) * (U^5 * D^3) + (((8 / 323):ℝ) * X^0) * (U^4 * D^5)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 13 4 u x (fun U X D : ℝ => ((((1 / 1615):ℝ) * X^2) * (U^7 * D^0) + ((((28 / 1615):ℝ) * X^1) * (U^6 * D^2) + (((56 / 1615):ℝ) * X^0) * (U^5 * D^4)))) (fun v => mx14_4 v x) (fun U X D : ℝ => ((((1 / 323):ℝ) * X^2) * (U^6 * D^1) + ((((8 / 323):ℝ) * X^1) * (U^5 * D^3) + (((8 / 323):ℝ) * X^0) * (U^4 * D^5))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 7).mul (hd.pow 0)).const_mul (((1 / 1615):ℝ) * X^2)).add ((((hu.pow 6).mul (hd.pow 2)).const_mul (((28 / 1615):ℝ) * X^1)).add (((hu.pow 5).mul (hd.pow 4)).const_mul (((56 / 1615):ℝ) * X^0)))
  convert hh using 1
  norm_num; ring

lemma mx12_6 (u x : V) : moment2 12 6 u x =
    (fun U X D : ℝ => (((((1 / 4199):ℝ) * X^3) * (U^6 * D^0) + (((36 / 4199):ℝ) * X^2) * (U^5 * D^2)) + ((((120 / 4199):ℝ) * X^1) * (U^4 * D^4) + (((64 / 4199):ℝ) * X^0) * (U^3 * D^6)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 12 5 u x (fun U X D : ℝ => ((((1 / 323):ℝ) * X^2) * (U^6 * D^1) + ((((8 / 323):ℝ) * X^1) * (U^5 * D^3) + (((8 / 323):ℝ) * X^0) * (U^4 * D^5)))) (fun v => mx13_5 v x) (fun U X D : ℝ => (((((1 / 4199):ℝ) * X^3) * (U^6 * D^0) + (((36 / 4199):ℝ) * X^2) * (U^5 * D^2)) + ((((120 / 4199):ℝ) * X^1) * (U^4 * D^4) + (((64 / 4199):ℝ) * X^0) * (U^3 * D^6))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 6).mul (hd.pow 1)).const_mul (((1 / 323):ℝ) * X^2)).add ((((hu.pow 5).mul (hd.pow 3)).const_mul (((8 / 323):ℝ) * X^1)).add (((hu.pow 4).mul (hd.pow 5)).const_mul (((8 / 323):ℝ) * X^0)))
  convert hh using 1
  norm_num; ring

lemma mx11_7 (u x : V) : moment2 11 7 u x =
    (fun U X D : ℝ => (((((7 / 4199):ℝ) * X^3) * (U^5 * D^1) + (((70 / 4199):ℝ) * X^2) * (U^4 * D^3)) + ((((112 / 4199):ℝ) * X^1) * (U^3 * D^5) + (((32 / 4199):ℝ) * X^0) * (U^2 * D^7)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 11 6 u x (fun U X D : ℝ => (((((1 / 4199):ℝ) * X^3) * (U^6 * D^0) + (((36 / 4199):ℝ) * X^2) * (U^5 * D^2)) + ((((120 / 4199):ℝ) * X^1) * (U^4 * D^4) + (((64 / 4199):ℝ) * X^0) * (U^3 * D^6)))) (fun v => mx12_6 v x) (fun U X D : ℝ => (((((7 / 4199):ℝ) * X^3) * (U^5 * D^1) + (((70 / 4199):ℝ) * X^2) * (U^4 * D^3)) + ((((112 / 4199):ℝ) * X^1) * (U^3 * D^5) + (((32 / 4199):ℝ) * X^0) * (U^2 * D^7))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((((hu.pow 6).mul (hd.pow 0)).const_mul (((1 / 4199):ℝ) * X^3)).add (((hu.pow 5).mul (hd.pow 2)).const_mul (((36 / 4199):ℝ) * X^2))).add ((((hu.pow 4).mul (hd.pow 4)).const_mul (((120 / 4199):ℝ) * X^1)).add (((hu.pow 3).mul (hd.pow 6)).const_mul (((64 / 4199):ℝ) * X^0)))
  convert hh using 1
  norm_num; ring

lemma mx10_8 (u x : V) : moment2 10 8 u x =
    (fun U X D : ℝ => (((((7 / 46189):ℝ) * X^4) * (U^5 * D^0) + (((280 / 46189):ℝ) * X^3) * (U^4 * D^2)) + ((((1120 / 46189):ℝ) * X^2) * (U^3 * D^4) + ((((896 / 46189):ℝ) * X^1) * (U^2 * D^6) + (((128 / 46189):ℝ) * X^0) * (U^1 * D^8))))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 10 7 u x (fun U X D : ℝ => (((((7 / 4199):ℝ) * X^3) * (U^5 * D^1) + (((70 / 4199):ℝ) * X^2) * (U^4 * D^3)) + ((((112 / 4199):ℝ) * X^1) * (U^3 * D^5) + (((32 / 4199):ℝ) * X^0) * (U^2 * D^7)))) (fun v => mx11_7 v x) (fun U X D : ℝ => (((((7 / 46189):ℝ) * X^4) * (U^5 * D^0) + (((280 / 46189):ℝ) * X^3) * (U^4 * D^2)) + ((((1120 / 46189):ℝ) * X^2) * (U^3 * D^4) + ((((896 / 46189):ℝ) * X^1) * (U^2 * D^6) + (((128 / 46189):ℝ) * X^0) * (U^1 * D^8)))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((((hu.pow 5).mul (hd.pow 1)).const_mul (((7 / 4199):ℝ) * X^3)).add (((hu.pow 4).mul (hd.pow 3)).const_mul (((70 / 4199):ℝ) * X^2))).add ((((hu.pow 3).mul (hd.pow 5)).const_mul (((112 / 4199):ℝ) * X^1)).add (((hu.pow 2).mul (hd.pow 7)).const_mul (((32 / 4199):ℝ) * X^0)))
  convert hh using 1
  norm_num; ring

lemma mx8_10 (u x : V) : moment2 8 10 u x =
    (fun U X D : ℝ => (((((7 / 46189):ℝ) * X^5) * (U^4 * D^0) + (((280 / 46189):ℝ) * X^4) * (U^3 * D^2)) + ((((1120 / 46189):ℝ) * X^3) * (U^2 * D^4) + ((((896 / 46189):ℝ) * X^2) * (U^1 * D^6) + (((128 / 46189):ℝ) * X^1) * (U^0 * D^8))))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  have h : moment2 8 10 u x = moment2 10 8 x u := by
    unfold moment2
    exact ave_congr fun _ _ => mul_comm _ _
  rw [h, mx10_8,dotProduct_comm x u]
  ring

lemma mx9_9 (u x : V) : moment2 9 9 u x =
    (fun U X D : ℝ => (((((63 / 46189):ℝ) * X^4) * (U^4 * D^1) + (((672 / 46189):ℝ) * X^3) * (U^3 * D^3)) + ((((6048 / 230945):ℝ) * X^2) * (U^2 * D^5) + ((((2304 / 230945):ℝ) * X^1) * (U^1 * D^7) + (((128 / 230945):ℝ) * X^0) * (U^0 * D^9))))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 9 8 u x (fun U X D : ℝ => (((((7 / 46189):ℝ) * X^4) * (U^5 * D^0) + (((280 / 46189):ℝ) * X^3) * (U^4 * D^2)) + ((((1120 / 46189):ℝ) * X^2) * (U^3 * D^4) + ((((896 / 46189):ℝ) * X^1) * (U^2 * D^6) + (((128 / 46189):ℝ) * X^0) * (U^1 * D^8))))) (fun v => mx10_8 v x) (fun U X D : ℝ => (((((63 / 46189):ℝ) * X^4) * (U^4 * D^1) + (((672 / 46189):ℝ) * X^3) * (U^3 * D^3)) + ((((6048 / 230945):ℝ) * X^2) * (U^2 * D^5) + ((((2304 / 230945):ℝ) * X^1) * (U^1 * D^7) + (((128 / 230945):ℝ) * X^0) * (U^0 * D^9)))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((((hu.pow 5).mul (hd.pow 0)).const_mul (((7 / 46189):ℝ) * X^4)).add (((hu.pow 4).mul (hd.pow 2)).const_mul (((280 / 46189):ℝ) * X^3))).add ((((hu.pow 3).mul (hd.pow 4)).const_mul (((1120 / 46189):ℝ) * X^2)).add ((((hu.pow 2).mul (hd.pow 6)).const_mul (((896 / 46189):ℝ) * X^1)).add (((hu.pow 1).mul (hd.pow 8)).const_mul (((128 / 46189):ℝ) * X^0))))
  convert hh using 1
  norm_num; ring

lemma mx20_0 (u x : V) : moment2 20 0 u x =
    (fun U X D : ℝ => (((1 / 21):ℝ) * X^0) * (U^10 * D^0)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  simp only [moment2,pow_zero,mul_one,sphere10]
  ring

lemma mx19_1 (u x : V) : moment2 19 1 u x =
    (fun U X D : ℝ => (((1 / 21):ℝ) * X^0) * (U^9 * D^1)) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 19 0 u x (fun U X D : ℝ => (((1 / 21):ℝ) * X^0) * (U^10 * D^0)) (fun v => mx20_0 v x) (fun U X D : ℝ => (((1 / 21):ℝ) * X^0) * (U^9 * D^1))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 10).mul (hd.pow 0)).const_mul (((1 / 21):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx18_2 (u x : V) : moment2 18 2 u x =
    (fun U X D : ℝ => ((((1 / 399):ℝ) * X^1) * (U^9 * D^0) + (((6 / 133):ℝ) * X^0) * (U^8 * D^2))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 18 1 u x (fun U X D : ℝ => (((1 / 21):ℝ) * X^0) * (U^9 * D^1)) (fun v => mx19_1 v x) (fun U X D : ℝ => ((((1 / 399):ℝ) * X^1) * (U^9 * D^0) + (((6 / 133):ℝ) * X^0) * (U^8 * D^2)))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((hu.pow 9).mul (hd.pow 1)).const_mul (((1 / 21):ℝ) * X^0)
  convert hh using 1
  norm_num; ring

lemma mx17_3 (u x : V) : moment2 17 3 u x =
    (fun U X D : ℝ => ((((1 / 133):ℝ) * X^1) * (U^8 * D^1) + (((16 / 399):ℝ) * X^0) * (U^7 * D^3))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 17 2 u x (fun U X D : ℝ => ((((1 / 399):ℝ) * X^1) * (U^9 * D^0) + (((6 / 133):ℝ) * X^0) * (U^8 * D^2))) (fun v => mx18_2 v x) (fun U X D : ℝ => ((((1 / 133):ℝ) * X^1) * (U^8 * D^1) + (((16 / 399):ℝ) * X^0) * (U^7 * D^3)))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 9).mul (hd.pow 0)).const_mul (((1 / 399):ℝ) * X^1)).add (((hu.pow 8).mul (hd.pow 2)).const_mul (((6 / 133):ℝ) * X^0))
  convert hh using 1
  norm_num; ring

lemma mx16_4 (u x : V) : moment2 16 4 u x =
    (fun U X D : ℝ => ((((1 / 2261):ℝ) * X^2) * (U^8 * D^0) + ((((32 / 2261):ℝ) * X^1) * (U^7 * D^2) + (((32 / 969):ℝ) * X^0) * (U^6 * D^4)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 16 3 u x (fun U X D : ℝ => ((((1 / 133):ℝ) * X^1) * (U^8 * D^1) + (((16 / 399):ℝ) * X^0) * (U^7 * D^3))) (fun v => mx17_3 v x) (fun U X D : ℝ => ((((1 / 2261):ℝ) * X^2) * (U^8 * D^0) + ((((32 / 2261):ℝ) * X^1) * (U^7 * D^2) + (((32 / 969):ℝ) * X^0) * (U^6 * D^4))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 8).mul (hd.pow 1)).const_mul (((1 / 133):ℝ) * X^1)).add (((hu.pow 7).mul (hd.pow 3)).const_mul (((16 / 399):ℝ) * X^0))
  convert hh using 1
  norm_num; ring

lemma mx15_5 (u x : V) : moment2 15 5 u x =
    (fun U X D : ℝ => ((((5 / 2261):ℝ) * X^2) * (U^7 * D^1) + ((((20 / 969):ℝ) * X^1) * (U^6 * D^3) + (((8 / 323):ℝ) * X^0) * (U^5 * D^5)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 15 4 u x (fun U X D : ℝ => ((((1 / 2261):ℝ) * X^2) * (U^8 * D^0) + ((((32 / 2261):ℝ) * X^1) * (U^7 * D^2) + (((32 / 969):ℝ) * X^0) * (U^6 * D^4)))) (fun v => mx16_4 v x) (fun U X D : ℝ => ((((5 / 2261):ℝ) * X^2) * (U^7 * D^1) + ((((20 / 969):ℝ) * X^1) * (U^6 * D^3) + (((8 / 323):ℝ) * X^0) * (U^5 * D^5))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 8).mul (hd.pow 0)).const_mul (((1 / 2261):ℝ) * X^2)).add ((((hu.pow 7).mul (hd.pow 2)).const_mul (((32 / 2261):ℝ) * X^1)).add (((hu.pow 6).mul (hd.pow 4)).const_mul (((32 / 969):ℝ) * X^0)))
  convert hh using 1
  norm_num; ring

lemma mx14_6 (u x : V) : moment2 14 6 u x =
    (fun U X D : ℝ => (((((1 / 6783):ℝ) * X^3) * (U^7 * D^0) + (((2 / 323):ℝ) * X^2) * (U^6 * D^2)) + ((((8 / 323):ℝ) * X^1) * (U^5 * D^4) + (((16 / 969):ℝ) * X^0) * (U^4 * D^6)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 14 5 u x (fun U X D : ℝ => ((((5 / 2261):ℝ) * X^2) * (U^7 * D^1) + ((((20 / 969):ℝ) * X^1) * (U^6 * D^3) + (((8 / 323):ℝ) * X^0) * (U^5 * D^5)))) (fun v => mx15_5 v x) (fun U X D : ℝ => (((((1 / 6783):ℝ) * X^3) * (U^7 * D^0) + (((2 / 323):ℝ) * X^2) * (U^6 * D^2)) + ((((8 / 323):ℝ) * X^1) * (U^5 * D^4) + (((16 / 969):ℝ) * X^0) * (U^4 * D^6))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := (((hu.pow 7).mul (hd.pow 1)).const_mul (((5 / 2261):ℝ) * X^2)).add ((((hu.pow 6).mul (hd.pow 3)).const_mul (((20 / 969):ℝ) * X^1)).add (((hu.pow 5).mul (hd.pow 5)).const_mul (((8 / 323):ℝ) * X^0)))
  convert hh using 1
  norm_num; ring

lemma mx13_7 (u x : V) : moment2 13 7 u x =
    (fun U X D : ℝ => (((((1 / 969):ℝ) * X^3) * (U^6 * D^1) + (((4 / 323):ℝ) * X^2) * (U^5 * D^3)) + ((((8 / 323):ℝ) * X^1) * (U^4 * D^5) + (((64 / 6783):ℝ) * X^0) * (U^3 * D^7)))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 13 6 u x (fun U X D : ℝ => (((((1 / 6783):ℝ) * X^3) * (U^7 * D^0) + (((2 / 323):ℝ) * X^2) * (U^6 * D^2)) + ((((8 / 323):ℝ) * X^1) * (U^5 * D^4) + (((16 / 969):ℝ) * X^0) * (U^4 * D^6)))) (fun v => mx14_6 v x) (fun U X D : ℝ => (((((1 / 969):ℝ) * X^3) * (U^6 * D^1) + (((4 / 323):ℝ) * X^2) * (U^5 * D^3)) + ((((8 / 323):ℝ) * X^1) * (U^4 * D^5) + (((64 / 6783):ℝ) * X^0) * (U^3 * D^7))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((((hu.pow 7).mul (hd.pow 0)).const_mul (((1 / 6783):ℝ) * X^3)).add (((hu.pow 6).mul (hd.pow 2)).const_mul (((2 / 323):ℝ) * X^2))).add ((((hu.pow 5).mul (hd.pow 4)).const_mul (((8 / 323):ℝ) * X^1)).add (((hu.pow 4).mul (hd.pow 6)).const_mul (((16 / 969):ℝ) * X^0)))
  convert hh using 1
  norm_num; ring

lemma mx12_8 (u x : V) : moment2 12 8 u x =
    (fun U X D : ℝ => (((((1 / 12597):ℝ) * X^4) * (U^6 * D^0) + (((16 / 4199):ℝ) * X^3) * (U^5 * D^2)) + ((((80 / 4199):ℝ) * X^2) * (U^4 * D^4) + ((((256 / 12597):ℝ) * X^1) * (U^3 * D^6) + (((128 / 29393):ℝ) * X^0) * (U^2 * D^8))))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 12 7 u x (fun U X D : ℝ => (((((1 / 969):ℝ) * X^3) * (U^6 * D^1) + (((4 / 323):ℝ) * X^2) * (U^5 * D^3)) + ((((8 / 323):ℝ) * X^1) * (U^4 * D^5) + (((64 / 6783):ℝ) * X^0) * (U^3 * D^7)))) (fun v => mx13_7 v x) (fun U X D : ℝ => (((((1 / 12597):ℝ) * X^4) * (U^6 * D^0) + (((16 / 4199):ℝ) * X^3) * (U^5 * D^2)) + ((((80 / 4199):ℝ) * X^2) * (U^4 * D^4) + ((((256 / 12597):ℝ) * X^1) * (U^3 * D^6) + (((128 / 29393):ℝ) * X^0) * (U^2 * D^8)))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((((hu.pow 6).mul (hd.pow 1)).const_mul (((1 / 969):ℝ) * X^3)).add (((hu.pow 5).mul (hd.pow 3)).const_mul (((4 / 323):ℝ) * X^2))).add ((((hu.pow 4).mul (hd.pow 5)).const_mul (((8 / 323):ℝ) * X^1)).add (((hu.pow 3).mul (hd.pow 7)).const_mul (((64 / 6783):ℝ) * X^0)))
  convert hh using 1
  norm_num; ring

lemma mx11_9 (u x : V) : moment2 11 9 u x =
    (fun U X D : ℝ => (((((3 / 4199):ℝ) * X^4) * (U^5 * D^1) + (((40 / 4199):ℝ) * X^3) * (U^4 * D^3)) + ((((96 / 4199):ℝ) * X^2) * (U^3 * D^5) + ((((384 / 29393):ℝ) * X^1) * (U^2 * D^7) + (((128 / 88179):ℝ) * X^0) * (U^1 * D^9))))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 11 8 u x (fun U X D : ℝ => (((((1 / 12597):ℝ) * X^4) * (U^6 * D^0) + (((16 / 4199):ℝ) * X^3) * (U^5 * D^2)) + ((((80 / 4199):ℝ) * X^2) * (U^4 * D^4) + ((((256 / 12597):ℝ) * X^1) * (U^3 * D^6) + (((128 / 29393):ℝ) * X^0) * (U^2 * D^8))))) (fun v => mx12_8 v x) (fun U X D : ℝ => (((((3 / 4199):ℝ) * X^4) * (U^5 * D^1) + (((40 / 4199):ℝ) * X^3) * (U^4 * D^3)) + ((((96 / 4199):ℝ) * X^2) * (U^3 * D^5) + ((((384 / 29393):ℝ) * X^1) * (U^2 * D^7) + (((128 / 88179):ℝ) * X^0) * (U^1 * D^9)))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((((hu.pow 6).mul (hd.pow 0)).const_mul (((1 / 12597):ℝ) * X^4)).add (((hu.pow 5).mul (hd.pow 2)).const_mul (((16 / 4199):ℝ) * X^3))).add ((((hu.pow 4).mul (hd.pow 4)).const_mul (((80 / 4199):ℝ) * X^2)).add ((((hu.pow 3).mul (hd.pow 6)).const_mul (((256 / 12597):ℝ) * X^1)).add (((hu.pow 2).mul (hd.pow 8)).const_mul (((128 / 29393):ℝ) * X^0))))
  convert hh using 1
  norm_num; ring

lemma mx10_10 (u x : V) : moment2 10 10 u x =
    (fun U X D : ℝ => (((((3 / 46189):ℝ) * X^5) * (U^5 * D^0) + ((((150 / 46189):ℝ) * X^4) * (U^4 * D^2) + (((800 / 46189):ℝ) * X^3) * (U^3 * D^4))) + ((((960 / 46189):ℝ) * X^2) * (U^2 * D^6) + ((((1920 / 323323):ℝ) * X^1) * (U^1 * D^8) + (((256 / 969969):ℝ) * X^0) * (U^0 * D^10))))) (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  apply differentiated 10 9 u x (fun U X D : ℝ => (((((3 / 4199):ℝ) * X^4) * (U^5 * D^1) + (((40 / 4199):ℝ) * X^3) * (U^4 * D^3)) + ((((96 / 4199):ℝ) * X^2) * (U^3 * D^5) + ((((384 / 29393):ℝ) * X^1) * (U^2 * D^7) + (((128 / 88179):ℝ) * X^0) * (U^1 * D^9))))) (fun v => mx11_9 v x) (fun U X D : ℝ => (((((3 / 46189):ℝ) * X^5) * (U^5 * D^0) + ((((150 / 46189):ℝ) * X^4) * (U^4 * D^2) + (((800 / 46189):ℝ) * X^3) * (U^3 * D^4))) + ((((960 / 46189):ℝ) * X^2) * (U^2 * D^6) + ((((1920 / 323323):ℝ) * X^1) * (U^1 * D^8) + (((256 / 969969):ℝ) * X^0) * (U^0 * D^10)))))
  intro U X D
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const (2*D)).const_add U).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const X)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add D
  have hh := ((((hu.pow 5).mul (hd.pow 1)).const_mul (((3 / 4199):ℝ) * X^4)).add (((hu.pow 4).mul (hd.pow 3)).const_mul (((40 / 4199):ℝ) * X^3))).add ((((hu.pow 3).mul (hd.pow 5)).const_mul (((96 / 4199):ℝ) * X^2)).add ((((hu.pow 2).mul (hd.pow 7)).const_mul (((384 / 29393):ℝ) * X^1)).add (((hu.pow 1).mul (hd.pow 9)).const_mul (((128 / 88179):ℝ) * X^0))))
  convert hh using 1
  norm_num; ring

end ConvexDecic310.Plane
