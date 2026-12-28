module
public import ConvexDecic310.Frame
public import ConvexDecic310.Avg
public import ConvexDecic310.Gram

@[expose] public section
open Finset MvPolynomial
noncomputable section
namespace ConvexDecic310.Plane
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option linter.unusedVariables false

theorem balanced_plane (p : P) (hp : p.IsHomogeneous 10) (hb : Balanced p)
    (hn : ∀ x v : V, 0 ≤ eval x (hess p v)) : IsSOS310 (corrected p) := by
  let L (x : V) := (1287 / 90 : ℝ) • totalAve (fun s => op baseOp (frame s) x)
  have hL (x u : V) : L x (form u ^ 10) = probeL x (form u ^ 10) := by
    change (1287 / 90 : ℝ) * ave (fun s => op baseOp (frame s) x (form u ^ 10)) =
      probe (form u^10) x
    rw [probe_pure,dotProduct_comm x u,← average_identity]
    have hh : ave (fun s => op baseOp (frame s) x (form u ^ 10)) =
        ave (fun s => 90 * body (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) (s ⬝ᵥ u) (s ⬝ᵥ x)) := by
      refine ave_congr fun s hs => ?_
      rw [op_eval op_matches,respond,frame_proj s hs,frame_proj s hs,frame_proj s hs,
        frame_last s hs,frame_last s hs, ← sq, ← sq,toBody]
    rw [hh,ave_mul]
    ring
  have he (x : V) : L x p = 1024 * eval x (corrected p) := by
    have hK : ∀ g : P, g.IsHomogeneous 1 → (L x - probeL x) (g^10) = 0 := by
      intro g h
      obtain ⟨u,rfl⟩ := form_exists g h
      rw [LinearMap.sub_apply,hL,sub_self]
    have hh := powers_span _ 10 hK p hp
    rw [LinearMap.sub_apply, sub_eq_zero] at hh
    rw [hh]
    change probe p x = _
    rw [probe, balanced_score hp hb, sub_self, mul_zero, sub_zero]
  have hgood : Good fun x => L x p :=
    Good.mul (by norm_num : (0:ℝ) ≤ 1287 / 90)
      (aveGood (fun s x => op baseOp (frame s) x p) fun _ _ => op_good gp_good _ p hp hn)
  apply Good.finish
  simpa only [he, ← mul_assoc, show (1/1024:ℝ)*1024 = 1 by norm_num, one_mul]
    using Good.mul (show (0:ℝ) ≤ 1/1024 by norm_num) hgood

theorem corrected_sos {p : P} (hp : p.IsHomogeneous 10) (hc : Cv p)
    (hb : Balanced p) : IsSOS310 (corrected p) :=
  balanced_plane p hp hb (hess_psd hc)

end ConvexDecic310.Plane

namespace ConvexDecic310
theorem convex_decic3_sos (f : MvPolynomial (Fin 3) ℝ) (hf : f.IsHomogeneous 10)
    (hc : ConvexOn ℝ Set.univ fun x : Fin 3 → ℝ => eval x f) : IsSOS310 f :=
  reduction Plane.balanced_plane f hf hc

theorem convex_decic3_sos_explicit (f : MvPolynomial (Fin 3) ℝ) (hf : f.IsHomogeneous 10)
    (hc : ConvexOn ℝ Set.univ fun x : Fin 3 → ℝ => eval x f) :
    ∃ (m : ℕ) (s : Fin m → MvPolynomial (Fin 3) ℝ),
      (∀ i, (s i).IsHomogeneous 5) ∧ f = ∑ i, s i ^ 2 :=
  convex_decic3_sos f hf hc
end ConvexDecic310
