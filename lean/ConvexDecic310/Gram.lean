module
public import ConvexDecic310.Interp
public import ConvexDecic310.Fourier
public import ConvexDecic310.Transfer

@[expose] public section
open Finset MvPolynomial
noncomputable section
namespace ConvexDecic310.Plane
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option linter.unusedVariables false

theorem gp_good : Positive baseOp := by
  intro A
  have hh : baseOp (atom A) = gpAt A := _root_.funext (base_atom A)
  rw [hh]
  change Good (fun x => gpAt A x)
  simp only [gpAt, fourier]
  exact kernel_good _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end ConvexDecic310.Plane
