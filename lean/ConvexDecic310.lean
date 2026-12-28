import ConvexDecic310.SOS
open MvPolynomial Finset ConvexDecic310

theorem convex_decic3_sos (f : MvPolynomial (Fin 3) ℝ) (hf : f.IsHomogeneous 10)
    (hc : ConvexOn ℝ Set.univ fun x : Fin 3 → ℝ => eval x f) :
    ConvexDecic310.IsSOS310 f :=
  ConvexDecic310.convex_decic3_sos f hf hc

theorem convex_decic3_sos_explicit (f : MvPolynomial (Fin 3) ℝ) (hf : f.IsHomogeneous 10)
    (hc : ConvexOn ℝ Set.univ fun x : Fin 3 → ℝ => eval x f) :
    ∃ (m : ℕ) (s : Fin m → MvPolynomial (Fin 3) ℝ),
      (∀ i, (s i).IsHomogeneous 5) ∧ f = ∑ i, s i ^ 2 :=
  ConvexDecic310.convex_decic3_sos_explicit f hf hc

theorem corrected_sos {p : ConvexDecic310.P} (hp : p.IsHomogeneous 10)
    (hc : Cv p) (hb : Balanced p) : IsSOS310 (corrected p) :=
  ConvexDecic310.Plane.corrected_sos hp hc hb

theorem decic_margin :
    115 / 100000 < (76787268176482325 : ℝ) / 66705449726707663970 := by norm_num

#print axioms convex_decic3_sos
#print axioms convex_decic3_sos_explicit
#print axioms corrected_sos
#print axioms decic_margin
