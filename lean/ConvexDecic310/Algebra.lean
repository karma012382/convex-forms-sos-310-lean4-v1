module

public import ConvexDecic310.Finite
public import Mathlib.Data.Nat.Factors

@[expose] public section

/-! Real quintic transfer and reflection for integer polynomial identities. -/

section PartFunc
open MvPolynomial Finset
noncomputable section
namespace ConvexDecic310
namespace Plane

def Good (f : V → ℝ) : Prop := ∃ p : P, IsSOS310 p ∧ ∀ x, f x = eval x p
def Deg (d : ℕ) (f : V → ℝ) : Prop := ∃ p : P, p.IsHomogeneous d ∧ ∀ x, f x = eval x p

lemma Deg.add {d : ℕ} {f g} (hf : Deg d f) (hg : Deg d g) : Deg d fun x => f x + g x := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨p+q,hp.add hq,fun x => by simp only [ep,eq,map_add]⟩

lemma Deg.mul {d e : ℕ} {f g} (hf : Deg d f) (hg : Deg e g) : Deg (d+e) fun x => f x * g x := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨p*q,hp.mul hq,fun x => by simp only [ep,eq,map_mul]⟩

lemma Deg.pow {d : ℕ} {f} (hf : Deg d f) (k : ℕ) : Deg (d*k) fun x => f x ^ k := by
  obtain ⟨p,hp,ep⟩ := hf
  exact ⟨p^k,hp.pow k,fun x => by simp only [ep,map_pow]⟩

lemma Deg.left {d : ℕ} (a : ℝ) {f} (hf : Deg d f) : Deg d fun x => a * f x := by
  obtain ⟨p,hp,ep⟩ := hf
  exact ⟨C a*p,hp.C_mul a,fun x => by simp only [ep,map_mul,eval_C]⟩

lemma Deg.var (i : I) : Deg 1 fun x => x i :=
  ⟨X i,isHomogeneous_X ℝ i,fun _ => by rw [eval_X]⟩

lemma Good.sq {f} (hf : Deg 5 f) : Good fun x => f x ^ 2 := by
  obtain ⟨p,hp,ep⟩ := hf
  refine ⟨p^2, ⟨1,fun _ => p,fun _ => hp,by simp⟩,fun x => by simp only [ep,map_pow]⟩

lemma Good.add {f g} (hf : Good f) (hg : Good g) : Good fun x => f x + g x := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨p+q,hp.add hq,fun x => by simp only [ep,eq,map_add]⟩

lemma Good.mul {a : ℝ} (ha : 0 ≤ a) {f} (hf : Good f) : Good fun x => a * f x := by
  obtain ⟨p,hp,ep⟩ := hf
  exact ⟨C a*p,hp.scale_nonneg ha,fun x => by simp only [ep,map_mul,eval_C]⟩

lemma Good.comp {f} (hf : Good f) (L : V →ₗ[ℝ] V) : Good fun x => f (L x) := by
  obtain ⟨p,hp,ep⟩ := hf
  exact ⟨pull L p,hp.pullback L,fun x => by simp only [ep,pull_eval]⟩

lemma Good.sum {κ : Type} [Fintype κ] (f : κ → V → ℝ) (hf : ∀ k, Good (f k)) :
    Good fun x => ∑ k, f k x := by
  unfold Good at hf
  choose p hp ep using hf
  exact ⟨∑ i,p i, IsSOS310.sum _ _ hp,fun x => by simp only [map_sum,ep]⟩

lemma Good.finish {p : P} (hf : Good fun x => eval x p) : IsSOS310 p := by
  obtain ⟨q,hq,he⟩ := hf
  rwa [MvPolynomial.funext (p := p) (q := q) he]

end Plane
end ConvexDecic310
end
end PartFunc

section PartAlg
open MvPolynomial Finset
noncomputable section
namespace ConvexDecic310
namespace Plane

namespace Cert
abbrev Tbl := List (ℕ × ℤ)

def mon (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (k.primeFactorsList.map v).prod

lemma mon_one (v : ℕ → ℝ) : mon v 1 = 1 := by simp [mon]
lemma mon_prime (v : ℕ → ℝ) (k : ℕ) (h : Nat.Prime k) : mon v k = v k := by
  simp [mon,h.ne_zero,Nat.primeFactorsList_prime h]
lemma mon_mul (v : ℕ → ℝ) (i j : ℕ) : mon v (i*j) = mon v i * mon v j := by
  by_cases hi : i = 0
  · simp [mon,hi]
  by_cases hj : j = 0
  · simp [mon,hj]
  simpa [mon,hi,hj,mul_ne_zero hi hj] using ((Nat.perm_primeFactorsList_mul hi hj).map v).prod_eq

def val (v : ℕ → ℝ) : Tbl → ℝ
  | [] => 0
  | (k,n)::s => n * mon v k + val v s

def place (k : ℕ) (n : ℤ) (s : Tbl) : Tbl :=
  if n == 0 then s else (k,n)::s

def pushMerge (i : ℕ) (n : ℤ) (s : Tbl) (f : Tbl → Tbl) : Tbl → Tbl
  | [] => (i,n)::s
  | (j,m)::t => if i == j then place i (n+m) (f t)
        else if i < j then (i,n)::f ((j,m)::t)
        else (j,m)::pushMerge i n s f t

def merge : Tbl → Tbl → Tbl
  | [] => id
  | (i,n)::s => pushMerge i n s (merge s)

lemma place_val (v : ℕ → ℝ) (k : ℕ) (n : ℤ) (s : Tbl) :
    val v (place k n s) = n * mon v k + val v s := by
  unfold place
  by_cases h : n = 0 <;> simp [h,val]

lemma merge_val (v : ℕ → ℝ) (s t : Tbl) : val v (merge s t) = val v s + val v t := by
  induction s generalizing t with
  | nil => simp [merge,val]
  | cons a s ih =>
    obtain ⟨i,n⟩ := a
    induction t with
    | nil => simp [merge,pushMerge,val]
    | cons b t it =>
      obtain ⟨j,m⟩ := b
      rw [merge] at it ⊢
      simp only [pushMerge,beq_iff_eq]
      split_ifs with h h'
      · subst j; rw [place_val, ih]; simp [val]; ring
      · rw [val, ih]; simp only [val]; ring
      · rw [val, it]; simp only [val]; ring

def shift (i : ℕ) (n : ℤ) : Tbl → Tbl
  | [] => []
  | (j,m)::s => (i*j,n*m)::shift i n s
def times (t : Tbl) : Tbl → Tbl
  | [] => []
  | (i,n)::s => merge (shift i n t) (times t s)
def pwr (s : Tbl) : ℕ → Tbl
  | 0 => [(1,1)]
  | n+1 => times s (pwr s n)

lemma shift_val (v : ℕ → ℝ) (i : ℕ) (n : ℤ) (s : Tbl) :
    val v (shift i n s) = (n * mon v i) * val v s := by
  induction s with
  | nil => simp [shift,val]
  | cons a s ih => obtain ⟨j,m⟩ := a; rw [shift, val, mon_mul, ih, val, Int.cast_mul]; ring

lemma times_val (v : ℕ → ℝ) (s t : Tbl) : val v (times t s) = val v s * val v t := by
  induction s with
  | nil => simp [times,val]
  | cons a s ih => obtain ⟨j,m⟩ := a; rw [times,merge_val,shift_val,ih,val]; ring

lemma pwr_val (v : ℕ → ℝ) (s : Tbl) (n : ℕ) : val v (pwr s n) = (val v s)^n := by
  induction n with
  | zero => simp [pwr,val,mon_one]
  | succ n ih => rw [pwr,times_val,ih,pow_succ]

inductive E where
  | var : ℕ → E
  | num : ℕ → E
  | neg : E → E
  | add : E → E → E
  | mul : E → E → E
  | pow : E → ℕ → E

def norm : E → Tbl
  | .num n => place 1 n []
  | .var i => [(i,1)]
  | .neg a => shift 1 (-1) (norm a)
  | .add a b => merge (norm a) (norm b)
  | .mul a b => times (norm b) (norm a)
  | .pow a n => pwr (norm a) n

def ev (v : ℕ → ℝ) : E → ℝ
  | .num n => if n == 0 then 0 else if n == 1 then 1 else n
  | .var i => mon v i
  | .neg a => -ev v a
  | .add a b => ev v a + ev v b
  | .mul a b => ev v a * ev v b
  | .pow a n => ev v a ^ n

theorem valid (v : ℕ → ℝ) (a : E) : ev v a = val v (norm a) := by
  induction a <;> simp [ev,norm,place_val,merge_val,shift_val,times_val,pwr_val,val,mon_one, *]
  split_ifs with h h' <;> simp_all

theorem sound (v : ℕ → ℝ) (a b : E) (h : norm a = norm b) : ev v a = ev v b := by
  rw [valid, valid, h]
end Cert

end Plane
end ConvexDecic310
end
end PartAlg

