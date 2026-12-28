module
public import ConvexDecic310.Algebra

@[expose] public section
open Finset MvPolynomial
noncomputable section
namespace ConvexDecic310.Plane
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option linter.unusedVariables false
def ca : Fin 11 → ℝ := ![390082841627245, 382358428921755, 360076469194380, 325665491633755, 282473781868005, 234049704976347, 183568396059880, 133518288073755, 85627940845005, 40947922601755, 0]
def sa : Fin 11 → ℝ := ![0, 77244127054900, 150031862164325, 214724499978300, 269022649398100, 312066273301796, 344190742612275, 366520790790700, 380568625977800, 387927687806100, 390082841627245]
def hw : Fin 11 → ℝ := ![379384306873314337781659361469605507088746500318619993885094466922197373657630834688000, 751257636088805251630007473841448837934347266787559478592919518898296221856912583772984, 729584797227886022618068350435120758134790373143053232815062588828637786391386565640192, 696120482370729792726812474312410008830295625989751787236409162444017761911422180108128, 654108412454039764949251332378574257105252804496330436105801762665804563399530176260771, 607020611311236365061653828122394242500152483578683801137481350451707839965820312500000, 557913912314403341049410947026260255281045652111633313560236449587824232917126518669312, 509221073510850625837447491145115076463825287227314588131488501296920326242244800774071, 462854898648610786842540480232186605197282137797845677254862760684756567264356463017984, 418027544899637113823686475745789309024227140217733166516983102509629326393569564568558, 193866998445801614720735525713537246959535208534132015110331207516160000000000000000000]
def vw : Fin 11 → ℝ := ![278484787161360899238637585511464230668330978702589307606567508922325028438093442121728000, 540537952238303307371096867880829087285588267088248000440472491897191330202417326822735144, 494350801011986863866205894041114536852941410202965044540668572549886293365059065879724032, 426603555407694555141541995749186510642172579626527501525318465718376950119184568689376288, 347686258017346181203388679276990781832280442250732322989828433322554947461061939714011161, 267359781127434706609982293526844634532180273752830203134067764040082693099975585937500000, 192695153100486069305891851049202253625034672898838508036120166159030014312729906084052992, 127998769370847237007829603041384686502658703427144491989685010052916226652541019539131541, 74495393330818951690466623117379426872129823288564170859946914018588232651778324589707264, 32091184066048814753278257092019878678331396147569739048962304202642523697158820622033578, 2551011709169342525988238057884573739547140361998008387442906292551680000000000000000000]

def gap : ℝ := 390082841627245
def nh : ℝ := 11918721348290630034082547480844884209039000960405314980693341743611904000000000000000000
def nv : ℝ := 5569709293082993857428615776688601202462391375496014597118161074352291840000000000000000000
abbrev PairFn := ℝ → ℝ → ℝ
def wh (f : PairFn) : ℝ :=
  (∑ i, hw i * (f (ca i) (sa i) + f (ca i) (-sa i))) / nh
def wv (f : PairFn) : ℝ :=
  (∑ i, vw i * (f (ca i) (sa i) + f (ca i) (-sa i))) / nv

def node (r z a b : ℝ) : V := ![r*a / gap^2, r*b / gap^2, z / gap]
def ave (F : V → ℝ) := wv fun r z => wh fun a b => F (node r z a b)
lemma circle (i : Fin 11) : ca i ^ 2 + sa i ^ 2 = gap^2 := by
  fin_cases i <;> norm_num [ca,sa,gap]

lemma node_unit (r z a b : ℝ) (hz : r^2+z^2 = gap^2) (ha : a^2+b^2 = gap^2) :
    node r z a b ⬝ᵥ node r z a b = 1 := by
  have hg : gap ≠ 0 := by norm_num [gap]
  simp [node,dotProduct,Fin.sum_univ_succ]
  field_simp
  linear_combination r^2 * ha + gap^2 * hz

lemma node_proj (u : V) (r z a b : ℝ) :
    node r z a b ⬝ᵥ u = (r * (a*u 0+b*u 1) + z*(gap*u 2)) / gap^2 := by
  have hg : gap ≠ 0 := by norm_num [gap]
  simp [node,dotProduct,Fin.sum_univ_succ]
  field_simp
  ring

lemma wh_add (f g : PairFn) : wh (fun a b => f a b + g a b) = wh f + wh g := by
  unfold wh
  rw [← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring
lemma wh_mul (c : ℝ) (f : PairFn) : wh (fun a b => c * f a b) = c * wh f := by
  unfold wh
  rw [← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring
lemma wh_one : wh (fun _ _ => 1) = 1 := by
  norm_num [wh,nh,hw,Fin.sum_univ_succ]
lemma wh_good (F : ℝ → ℝ → V → ℝ)
    (h : ∀ a b, a^2+b^2=gap^2 → Good (F a b)) :
    Good fun x => wh (fun a b => F a b x) := by
  have hn (i : Fin 11) : 0 ≤ hw i := by fin_cases i <;> norm_num [hw]
  have hh (i : Fin 11) := Good.mul (hn i) ((h _ _ (circle i)).add
    (h (ca i) (-sa i) (by rw [neg_sq,circle])))
  simpa only [wh,div_eq_inv_mul] using Good.mul
    (show (0:ℝ) ≤ nh⁻¹ by norm_num [nh]) (Good.sum _ hh)
lemma wh_congr {f g : PairFn} (h : ∀ a b, a^2+b^2=gap^2 → f a b = g a b) :
    wh f = wh g := by
  unfold wh
  congr 1
  exact sum_congr rfl fun i _ => by rw [h _ _ (circle i), h (ca i) (-sa i) (by rw [neg_sq,circle])]

lemma wv_add (f g : PairFn) : wv (fun a b => f a b + g a b) = wv f + wv g := by
  unfold wv
  rw [← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring
lemma wv_mul (c : ℝ) (f : PairFn) : wv (fun a b => c * f a b) = c * wv f := by
  unfold wv
  rw [← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring
lemma wv_one : wv (fun _ _ => 1) = 1 := by
  norm_num [wv,nv,vw,Fin.sum_univ_succ]
lemma wv_good (F : ℝ → ℝ → V → ℝ)
    (h : ∀ a b, a^2+b^2=gap^2 → Good (F a b)) :
    Good fun x => wv (fun a b => F a b x) := by
  have hn (i : Fin 11) : 0 ≤ vw i := by fin_cases i <;> norm_num [vw]
  have hh (i : Fin 11) := Good.mul (hn i) ((h _ _ (circle i)).add
    (h (ca i) (-sa i) (by rw [neg_sq,circle])))
  simpa only [wv,div_eq_inv_mul] using Good.mul
    (show (0:ℝ) ≤ nv⁻¹ by norm_num [nv]) (Good.sum _ hh)
lemma wv_congr {f g : PairFn} (h : ∀ a b, a^2+b^2=gap^2 → f a b = g a b) :
    wv f = wv g := by
  unfold wv
  congr 1
  exact sum_congr rfl fun i _ => by rw [h _ _ (circle i), h (ca i) (-sa i) (by rw [neg_sq,circle])]

lemma ave_add (f g : V → ℝ) : ave (fun a => f a + g a) = ave f + ave g := by
  simp only [ave,wh_add,wv_add]
lemma ave_mul (c : ℝ) (f : V → ℝ) : ave (fun a => c * f a) = c * ave f := by
  simp only [ave,wh_mul,wv_mul]
lemma ave_one : ave (fun _ => 1) = 1 := by simp only [ave,wh_one,wv_one]
lemma aveGood (F : V → V → ℝ) (h : ∀ s : V, s ⬝ᵥ s = 1 → Good (F s)) :
    Good fun x => ave (fun s => F s x) :=
  wv_good (fun r z x => wh (fun a b => F (node r z a b) x))
    fun r z hz => wh_good (fun a b x => F (node r z a b) x)
      fun a b ha => h _ (node_unit r z a b hz ha)
lemma ave_congr {f g : V → ℝ} (h : ∀ s, s ⬝ᵥ s = 1 → f s = g s) : ave f = ave g :=
  wv_congr fun r z hz => wh_congr fun a b ha => h _ (node_unit r z a b hz ha)

end ConvexDecic310.Plane
