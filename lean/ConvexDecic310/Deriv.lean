module
public import ConvexDecic310.Rule

@[expose] public section
open Finset MvPolynomial
noncomputable section
namespace ConvexDecic310.Plane
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option linter.unusedVariables false

lemma aveDeriv (F : ℝ → V → ℝ) (G : V → ℝ)
    (h : ∀ s, HasDerivAt (fun t => F t s) (G s) 0) :
    HasDerivAt (fun t => ave (F t)) (ave G) 0 := by
  unfold ave wv wh
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  apply HasDerivAt.add <;> apply HasDerivAt.div_const <;>
    apply HasDerivAt.fun_sum <;> intro j _ <;> apply HasDerivAt.const_mul <;>
    apply HasDerivAt.add <;> apply h

def moment2 (a b : ℕ) (u x : V) : ℝ :=
  ave (fun s => (s ⬝ᵥ u)^a * (s ⬝ᵥ x)^b)

lemma raiseMoment (a b : ℕ) (u x : V) (g : ℝ → ℝ → ℝ → ℝ)
    (hg : ∀ v, moment2 (a+1) b v x = g (v ⬝ᵥ v) (x ⬝ᵥ x) (v ⬝ᵥ x)) :
    HasDerivAt (fun t : ℝ => g (u ⬝ᵥ u + t * (2 * (u ⬝ᵥ x)) + t^2 * (x ⬝ᵥ x))
      (x ⬝ᵥ x) (u ⬝ᵥ x + t * (x ⬝ᵥ x))) (((a+1:ℕ):ℝ) * moment2 a (b+1) u x) 0 := by
  let F := fun (t : ℝ) (s : V) => (s ⬝ᵥ u + t * (s ⬝ᵥ x))^(a+1) * (s ⬝ᵥ x)^b
  let G := fun s : V => ((a+1:ℕ):ℝ) * ((s ⬝ᵥ u)^a * (s ⬝ᵥ x)^(b+1))
  have deriv : ∀ s, HasDerivAt (fun t => F t s) (G s) 0 := by
    intro s
    have hd := (((((hasDerivAt_id' (0:ℝ)).mul_const (s ⬝ᵥ x)).const_add
      (s ⬝ᵥ u)).pow (a+1)).mul_const ((s ⬝ᵥ x)^b))
    unfold G F
    convert hd using 1
    simp only [Nat.add_sub_cancel, one_mul, zero_mul, add_zero, pow_succ]
    ring
  have he (t : ℝ) : ave (F t) =
      g (u ⬝ᵥ u + t * (2 * (u ⬝ᵥ x)) + t^2 * (x ⬝ᵥ x))
        (x ⬝ᵥ x) (u ⬝ᵥ x + t * (x ⬝ᵥ x)) := by
    have e : ave (F t) = moment2 (a+1) b (u+t • x) x := by
      simp only [moment2, F, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [e, hg]
    simp only [dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul,
      dotProduct_comm x u]
    congr 1
    ring
  have h := aveDeriv F G deriv
  rw [_root_.funext he] at h
  simpa only [G,ave_mul,moment2] using h

lemma differentiated (a b : ℕ) (u x : V) (g : ℝ → ℝ → ℝ → ℝ)
    (hg : ∀ v, moment2 (a+1) b v x = g (v ⬝ᵥ v) (x ⬝ᵥ x) (v ⬝ᵥ x))
    (f : ℝ → ℝ → ℝ → ℝ)
    (hd : ∀ U X D : ℝ, HasDerivAt (fun t : ℝ =>
      g (U + t*(2*D) + t^2*X) X (D + t*X)) (((a+1:ℕ):ℝ) * f U X D) 0) :
    moment2 a (b+1) u x = f (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) :=
  mul_left_cancel₀ (by positivity : ((a+1:ℕ):ℝ) ≠ 0) ((raiseMoment a b u x g hg).unique (hd _ _ _))

end ConvexDecic310.Plane
