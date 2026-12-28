module
public import ConvexDecic310.Plane
public import ConvexDecic310.Rule

@[expose] public section
open Finset MvPolynomial
noncomputable section
namespace ConvexDecic310.Plane
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option linter.unusedVariables false

def frame (s : V) : V →ₗ[ℝ] V :=
  let v := axis 2 - s
  { toFun := fun x => x - (2 * (v ⬝ᵥ x) / (v ⬝ᵥ v)) • v
    map_add' := by
      intro x y
      rw [dotProduct_add, mul_add, add_div, add_smul]
      abel
    map_smul' := by
      intro a x
      rw [dotProduct_smul,RingHom.id_apply,smul_eq_mul]
      conv => rhs; rw [smul_sub,smul_smul]
      rw [show 2 * (a * (v ⬝ᵥ x)) / (v ⬝ᵥ v) = a * (2 * (v ⬝ᵥ x) / (v ⬝ᵥ v)) by ring] }

lemma frame_dot (s x y : V) : frame s x ⬝ᵥ frame s y = x ⬝ᵥ y := by
  let v := axis 2 - s
  change (x - (2 * (v ⬝ᵥ x) / (v ⬝ᵥ v)) • v) ⬝ᵥ (y - (2 * (v ⬝ᵥ y) / (v ⬝ᵥ v)) • v) = _
  by_cases h : v ⬝ᵥ v = 0
  · simp [h]
  simp only [sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,smul_eq_mul,dotProduct_comm x v]
  field_simp
  ring

lemma frame_last (s : V) (hs : s ⬝ᵥ s = 1) (x : V) : frame s x 2 = s ⬝ᵥ x := by
  let v := axis 2 - s
  change (x - (2 * (v ⬝ᵥ x) / (v ⬝ᵥ v)) • v) 2 = _
  by_cases h : v ⬝ᵥ v = 0
  · have he := dotProduct_self_eq_zero.mp h
    have ht : axis 2 = s := sub_eq_zero.mp he
    rw [he,smul_zero,sub_zero,← ht,axis,single_dotProduct,one_mul]
  have hv : v ⬝ᵥ v = 2 * v 2 := by
    simp [v,sub_dotProduct,dotProduct_sub,axis,dotProduct_single,single_dotProduct,hs]
    ring
  have hx : v ⬝ᵥ x = x 2 - s ⬝ᵥ x := by simp [v,axis,sub_dotProduct,single_dotProduct]
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hx]
  field_simp
  rw [hv]
  ring

lemma frame_proj (s : V) (hs : s ⬝ᵥ s = 1) (x y : V) :
    frame s x 0 * frame s y 0 + frame s x 1 * frame s y 1 =
     x ⬝ᵥ y - (s ⬝ᵥ x) * (s ⬝ᵥ y) := by
  have he (u v : V) : u ⬝ᵥ v = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
    simp [dotProduct,Fin.sum_univ_succ]; ring
  rw [← frame_dot s x y, he (frame s x), frame_last s hs, frame_last s hs,add_sub_cancel_right]

def totalAve (F : V → P →ₗ[ℝ] ℝ) : P →ₗ[ℝ] ℝ where
  toFun p := ave (fun s => F s p)
  map_add' := by intros; simp only [map_add,ave_add]
  map_smul' := by intros; simp only [map_smul,RingHom.id_apply,smul_eq_mul,ave_mul]

def probeL (x : V) : P →ₗ[ℝ] ℝ where
  toFun p := probe p x
  map_add' := fun p q => probe_lin p q x
  map_smul' := by intro c p; rw [← C_mul',probe_C]; rfl

end ConvexDecic310.Plane
