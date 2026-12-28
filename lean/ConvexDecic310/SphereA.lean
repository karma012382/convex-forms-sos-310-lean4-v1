module
public import ConvexDecic310.Vertical

@[expose] public section
open Finset MvPolynomial
noncomputable section
namespace ConvexDecic310.Plane
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option linter.unusedVariables false

lemma pair1 (r c h : ℝ) : ((r*h+c)^2+(r*h + -c)^2) / 2 = (((1 * c^2) * r^0) * h^0 + ((1 * c^0) * r^2) * h^2) := by ring
lemma sphere1 (u : V) : ave (fun s => (s ⬝ᵥ u)^2) = (u ⬝ᵥ u)^1/3 := by
  let f (r z : ℝ) := wh fun x y => (node r z x y ⬝ᵥ u)^2
  have hv : ave (fun s => (s ⬝ᵥ u)^2) = wv (fun r z => (f r z + f r (-z))/2) := by
    change wv f = _
    unfold wv
    congr 1
    exact sum_congr rfl fun i _ => by simp only [neg_neg]; ring
  have hf (r z : ℝ) : (f r z + f r (-z))/2 = (1/(gap^2)^2) * ((1 * (gap*u 2)^2 * ((1 / 1) * ((u 0)^2+(u 1)^2)^0)) * (r^0 * z^2) + (1 * (gap*u 2)^0 * ((152164623331986304599526290025 / 2) * ((u 0)^2+(u 1)^2)^1)) * (r^2 * z^0)) := by
    have he (x y : ℝ) :
        (node r z x y ⬝ᵥ u)^2 + (node r (-z) x y ⬝ᵥ u)^2 =
        (2/(gap^2)^2) * (((1 * (z*(gap*u 2))^2) * r^0) * (x*u 0+y*u 1)^0 + ((1 * (z*(gap*u 2))^0) * r^2) * (x*u 0+y*u 1)^2) := by
      rw [node_proj,node_proj,neg_mul,div_pow,div_pow,← pair1]
      ring
    unfold f
    rw [← wh_add]
    simp only [he,wh_add,wh_mul,horiz0,horiz1]
    ring
  rw [hv]
  simp only [hf,wv_add,wv_mul,vert0_1,vert1_0]
  simp only [gap,dotProduct,Fin.sum_univ_succ]
  norm_num
  ring

lemma pair2 (r c h : ℝ) : ((r*h+c)^4+(r*h + -c)^4) / 2 = (((1 * c^4) * r^0) * h^0 + (((6 * c^2) * r^2) * h^2 + ((1 * c^0) * r^4) * h^4)) := by ring
lemma sphere2 (u : V) : ave (fun s => (s ⬝ᵥ u)^4) = (u ⬝ᵥ u)^2/5 := by
  let f (r z : ℝ) := wh fun x y => (node r z x y ⬝ᵥ u)^4
  have hv : ave (fun s => (s ⬝ᵥ u)^4) = wv (fun r z => (f r z + f r (-z))/2) := by
    change wv f = _
    unfold wv
    congr 1
    exact sum_congr rfl fun i _ => by simp only [neg_neg]; ring
  have hf (r z : ℝ) : (f r z + f r (-z))/2 = (1/(gap^2)^4) * ((1 * (gap*u 2)^4 * ((1 / 1) * ((u 0)^2+(u 1)^2)^0)) * (r^0 * z^4) + ((6 * (gap*u 2)^2 * ((152164623331986304599526290025 / 2) * ((u 0)^2+(u 1)^2)^1)) * (r^2 * z^2) + (1 * (gap*u 2)^0 * ((69462217781295812613945222726405065585686222893421243501875 / 8) * ((u 0)^2+(u 1)^2)^2)) * (r^4 * z^0))) := by
    have he (x y : ℝ) :
        (node r z x y ⬝ᵥ u)^4 + (node r (-z) x y ⬝ᵥ u)^4 =
        (2/(gap^2)^4) * (((1 * (z*(gap*u 2))^4) * r^0) * (x*u 0+y*u 1)^0 + (((6 * (z*(gap*u 2))^2) * r^2) * (x*u 0+y*u 1)^2 + ((1 * (z*(gap*u 2))^0) * r^4) * (x*u 0+y*u 1)^4)) := by
      rw [node_proj,node_proj,neg_mul,div_pow,div_pow,← pair2]
      ring
    unfold f
    rw [← wh_add]
    simp only [he,wh_add,wh_mul,horiz0,horiz1,horiz2]
    ring
  rw [hv]
  simp only [hf,wv_add,wv_mul,vert0_2,vert1_1,vert2_0]
  simp only [gap,dotProduct,Fin.sum_univ_succ]
  norm_num
  ring

lemma pair3 (r c h : ℝ) : ((r*h+c)^6+(r*h + -c)^6) / 2 = ((((1 * c^6) * r^0) * h^0 + ((15 * c^4) * r^2) * h^2) + (((15 * c^2) * r^4) * h^4 + ((1 * c^0) * r^6) * h^6)) := by ring
lemma sphere3 (u : V) : ave (fun s => (s ⬝ᵥ u)^6) = (u ⬝ᵥ u)^3/7 := by
  let f (r z : ℝ) := wh fun x y => (node r z x y ⬝ᵥ u)^6
  have hv : ave (fun s => (s ⬝ᵥ u)^6) = wv (fun r z => (f r z + f r (-z))/2) := by
    change wv f = _
    unfold wv
    congr 1
    exact sum_congr rfl fun i _ => by simp only [neg_neg]; ring
  have hf (r z : ℝ) : (f r z + f r (-z))/2 = (1/(gap^2)^6) * (((1 * (gap*u 2)^6 * ((1 / 1) * ((u 0)^2+(u 1)^2)^0)) * (r^0 * z^6) + (15 * (gap*u 2)^4 * ((152164623331986304599526290025 / 2) * ((u 0)^2+(u 1)^2)^1)) * (r^2 * z^4)) + ((15 * (gap*u 2)^2 * ((69462217781295812613945222726405065585686222893421243501875 / 8) * ((u 0)^2+(u 1)^2)^2)) * (r^4 * z^2) + (1 * (gap*u 2)^0 * ((17616153674158797947299203737539296125064026988791536192857297780740929027002096468828125 / 16) * ((u 0)^2+(u 1)^2)^3)) * (r^6 * z^0))) := by
    have he (x y : ℝ) :
        (node r z x y ⬝ᵥ u)^6 + (node r (-z) x y ⬝ᵥ u)^6 =
        (2/(gap^2)^6) * ((((1 * (z*(gap*u 2))^6) * r^0) * (x*u 0+y*u 1)^0 + ((15 * (z*(gap*u 2))^4) * r^2) * (x*u 0+y*u 1)^2) + (((15 * (z*(gap*u 2))^2) * r^4) * (x*u 0+y*u 1)^4 + ((1 * (z*(gap*u 2))^0) * r^6) * (x*u 0+y*u 1)^6)) := by
      rw [node_proj,node_proj,neg_mul,div_pow,div_pow,← pair3]
      ring
    unfold f
    rw [← wh_add]
    simp only [he,wh_add,wh_mul,horiz0,horiz1,horiz2,horiz3]
    ring
  rw [hv]
  simp only [hf,wv_add,wv_mul,vert0_3,vert1_2,vert2_1,vert3_0]
  simp only [gap,dotProduct,Fin.sum_univ_succ]
  norm_num
  ring

lemma pair4 (r c h : ℝ) : ((r*h+c)^8+(r*h + -c)^8) / 2 = ((((1 * c^8) * r^0) * h^0 + ((28 * c^6) * r^2) * h^2) + (((70 * c^4) * r^4) * h^4 + (((28 * c^2) * r^6) * h^6 + ((1 * c^0) * r^8) * h^8))) := by ring
lemma sphere4 (u : V) : ave (fun s => (s ⬝ᵥ u)^8) = (u ⬝ᵥ u)^4/9 := by
  let f (r z : ℝ) := wh fun x y => (node r z x y ⬝ᵥ u)^8
  have hv : ave (fun s => (s ⬝ᵥ u)^8) = wv (fun r z => (f r z + f r (-z))/2) := by
    change wv f = _
    unfold wv
    congr 1
    exact sum_congr rfl fun i _ => by simp only [neg_neg]; ring
  have hf (r z : ℝ) : (f r z + f r (-z))/2 = (1/(gap^2)^8) * (((1 * (gap*u 2)^8 * ((1 / 1) * ((u 0)^2+(u 1)^2)^0)) * (r^0 * z^8) + (28 * (gap*u 2)^6 * ((152164623331986304599526290025 / 2) * ((u 0)^2+(u 1)^2)^1)) * (r^2 * z^6)) + ((70 * (gap*u 2)^4 * ((69462217781295812613945222726405065585686222893421243501875 / 8) * ((u 0)^2+(u 1)^2)^2)) * (r^4 * z^4) + ((28 * (gap*u 2)^2 * ((17616153674158797947299203737539296125064026988791536192857297780740929027002096468828125 / 16) * ((u 0)^2+(u 1)^2)^3)) * (r^6 * z^2) + (1 * (gap*u 2)^0 * ((18763887718707320639277128709157429537075838048354558095761424370515372972803540169267161222129827616975751884388671875 / 128) * ((u 0)^2+(u 1)^2)^4)) * (r^8 * z^0)))) := by
    have he (x y : ℝ) :
        (node r z x y ⬝ᵥ u)^8 + (node r (-z) x y ⬝ᵥ u)^8 =
        (2/(gap^2)^8) * ((((1 * (z*(gap*u 2))^8) * r^0) * (x*u 0+y*u 1)^0 + ((28 * (z*(gap*u 2))^6) * r^2) * (x*u 0+y*u 1)^2) + (((70 * (z*(gap*u 2))^4) * r^4) * (x*u 0+y*u 1)^4 + (((28 * (z*(gap*u 2))^2) * r^6) * (x*u 0+y*u 1)^6 + ((1 * (z*(gap*u 2))^0) * r^8) * (x*u 0+y*u 1)^8))) := by
      rw [node_proj,node_proj,neg_mul,div_pow,div_pow,← pair4]
      ring
    unfold f
    rw [← wh_add]
    simp only [he,wh_add,wh_mul,horiz0,horiz1,horiz2,horiz3,horiz4]
    ring
  rw [hv]
  simp only [hf,wv_add,wv_mul,vert0_4,vert1_3,vert2_2,vert3_1,vert4_0]
  simp only [gap,dotProduct,Fin.sum_univ_succ]
  norm_num
  ring

lemma pair5 (r c h : ℝ) : ((r*h+c)^10+(r*h + -c)^10) / 2 = ((((1 * c^10) * r^0) * h^0 + (((45 * c^8) * r^2) * h^2 + ((210 * c^6) * r^4) * h^4)) + (((210 * c^4) * r^6) * h^6 + (((45 * c^2) * r^8) * h^8 + ((1 * c^0) * r^10) * h^10))) := by ring
lemma sphere5 (u : V) : ave (fun s => (s ⬝ᵥ u)^10) = (u ⬝ᵥ u)^5/11 := by
  let f (r z : ℝ) := wh fun x y => (node r z x y ⬝ᵥ u)^10
  have hv : ave (fun s => (s ⬝ᵥ u)^10) = wv (fun r z => (f r z + f r (-z))/2) := by
    change wv f = _
    unfold wv
    congr 1
    exact sum_congr rfl fun i _ => by simp only [neg_neg]; ring
  have hf (r z : ℝ) : (f r z + f r (-z))/2 = (1/(gap^2)^10) * (((1 * (gap*u 2)^10 * ((1 / 1) * ((u 0)^2+(u 1)^2)^0)) * (r^0 * z^10) + ((45 * (gap*u 2)^8 * ((152164623331986304599526290025 / 2) * ((u 0)^2+(u 1)^2)^1)) * (r^2 * z^8) + (210 * (gap*u 2)^6 * ((69462217781295812613945222726405065585686222893421243501875 / 8) * ((u 0)^2+(u 1)^2)^2)) * (r^4 * z^6))) + ((210 * (gap*u 2)^4 * ((17616153674158797947299203737539296125064026988791536192857297780740929027002096468828125 / 16) * ((u 0)^2+(u 1)^2)^3)) * (r^6 * z^4) + ((45 * (gap*u 2)^2 * ((18763887718707320639277128709157429537075838048354558095761424370515372972803540169267161222129827616975751884388671875 / 128) * ((u 0)^2+(u 1)^2)^4)) * (r^8 * z^2) + (1 * (gap*u 2)^0 * ((5139359832529409824925644157586375906091686620448125733079263179841615883687453119076445066706369683938637738844281724865622108188397695840458984375 / 256) * ((u 0)^2+(u 1)^2)^5)) * (r^10 * z^0)))) := by
    have he (x y : ℝ) :
        (node r z x y ⬝ᵥ u)^10 + (node r (-z) x y ⬝ᵥ u)^10 =
        (2/(gap^2)^10) * ((((1 * (z*(gap*u 2))^10) * r^0) * (x*u 0+y*u 1)^0 + (((45 * (z*(gap*u 2))^8) * r^2) * (x*u 0+y*u 1)^2 + ((210 * (z*(gap*u 2))^6) * r^4) * (x*u 0+y*u 1)^4)) + (((210 * (z*(gap*u 2))^4) * r^6) * (x*u 0+y*u 1)^6 + (((45 * (z*(gap*u 2))^2) * r^8) * (x*u 0+y*u 1)^8 + ((1 * (z*(gap*u 2))^0) * r^10) * (x*u 0+y*u 1)^10))) := by
      rw [node_proj,node_proj,neg_mul,div_pow,div_pow,← pair5]
      ring
    unfold f
    rw [← wh_add]
    simp only [he,wh_add,wh_mul,horiz0,horiz1,horiz2,horiz3,horiz4,horiz5]
    ring
  rw [hv]
  simp only [hf,wv_add,wv_mul,vert0_5,vert1_4,vert2_3,vert3_2,vert4_1,vert5_0]
  simp only [gap,dotProduct,Fin.sum_univ_succ]
  norm_num
  ring

lemma pair6 (r c h : ℝ) : ((r*h+c)^12+(r*h + -c)^12) / 2 = ((((1 * c^12) * r^0) * h^0 + (((66 * c^10) * r^2) * h^2 + ((495 * c^8) * r^4) * h^4)) + ((((924 * c^6) * r^6) * h^6 + ((495 * c^4) * r^8) * h^8) + (((66 * c^2) * r^10) * h^10 + ((1 * c^0) * r^12) * h^12))) := by ring
lemma sphere6 (u : V) : ave (fun s => (s ⬝ᵥ u)^12) = (u ⬝ᵥ u)^6/13 := by
  let f (r z : ℝ) := wh fun x y => (node r z x y ⬝ᵥ u)^12
  have hv : ave (fun s => (s ⬝ᵥ u)^12) = wv (fun r z => (f r z + f r (-z))/2) := by
    change wv f = _
    unfold wv
    congr 1
    exact sum_congr rfl fun i _ => by simp only [neg_neg]; ring
  have hf (r z : ℝ) : (f r z + f r (-z))/2 = (1/(gap^2)^12) * (((1 * (gap*u 2)^12 * ((1 / 1) * ((u 0)^2+(u 1)^2)^0)) * (r^0 * z^12) + ((66 * (gap*u 2)^10 * ((152164623331986304599526290025 / 2) * ((u 0)^2+(u 1)^2)^1)) * (r^2 * z^10) + (495 * (gap*u 2)^8 * ((69462217781295812613945222726405065585686222893421243501875 / 8) * ((u 0)^2+(u 1)^2)^2)) * (r^4 * z^8))) + (((924 * (gap*u 2)^6 * ((17616153674158797947299203737539296125064026988791536192857297780740929027002096468828125 / 16) * ((u 0)^2+(u 1)^2)^3)) * (r^6 * z^6) + (495 * (gap*u 2)^4 * ((18763887718707320639277128709157429537075838048354558095761424370515372972803540169267161222129827616975751884388671875 / 128) * ((u 0)^2+(u 1)^2)^4)) * (r^8 * z^4)) + ((66 * (gap*u 2)^2 * ((5139359832529409824925644157586375906091686620448125733079263179841615883687453119076445066706369683938637738844281724865622108188397695840458984375 / 256) * ((u 0)^2+(u 1)^2)^5)) * (r^10 * z^2) + (1 * (gap*u 2)^0 * ((2867438761309385491180280969114824322219410566823712141459960070537120063792129495854724259857419293413845440505252693349422744307876135519395571519408593441708747050251708984375 / 1024) * ((u 0)^2+(u 1)^2)^6)) * (r^12 * z^0)))) := by
    have he (x y : ℝ) :
        (node r z x y ⬝ᵥ u)^12 + (node r (-z) x y ⬝ᵥ u)^12 =
        (2/(gap^2)^12) * ((((1 * (z*(gap*u 2))^12) * r^0) * (x*u 0+y*u 1)^0 + (((66 * (z*(gap*u 2))^10) * r^2) * (x*u 0+y*u 1)^2 + ((495 * (z*(gap*u 2))^8) * r^4) * (x*u 0+y*u 1)^4)) + ((((924 * (z*(gap*u 2))^6) * r^6) * (x*u 0+y*u 1)^6 + ((495 * (z*(gap*u 2))^4) * r^8) * (x*u 0+y*u 1)^8) + (((66 * (z*(gap*u 2))^2) * r^10) * (x*u 0+y*u 1)^10 + ((1 * (z*(gap*u 2))^0) * r^12) * (x*u 0+y*u 1)^12))) := by
      rw [node_proj,node_proj,neg_mul,div_pow,div_pow,← pair6]
      ring
    unfold f
    rw [← wh_add]
    simp only [he,wh_add,wh_mul,horiz0,horiz1,horiz2,horiz3,horiz4,horiz5,horiz6]
    ring
  rw [hv]
  simp only [hf,wv_add,wv_mul,vert0_6,vert1_5,vert2_4,vert3_3,vert4_2,vert5_1,vert6_0]
  simp only [gap,dotProduct,Fin.sum_univ_succ]
  norm_num
  ring

lemma pair7 (r c h : ℝ) : ((r*h+c)^14+(r*h + -c)^14) / 2 = (((((1 * c^14) * r^0) * h^0 + ((91 * c^12) * r^2) * h^2) + (((1001 * c^10) * r^4) * h^4 + ((3003 * c^8) * r^6) * h^6)) + ((((3003 * c^6) * r^8) * h^8 + ((1001 * c^4) * r^10) * h^10) + (((91 * c^2) * r^12) * h^12 + ((1 * c^0) * r^14) * h^14))) := by ring
lemma sphere7 (u : V) : ave (fun s => (s ⬝ᵥ u)^14) = (u ⬝ᵥ u)^7/15 := by
  let f (r z : ℝ) := wh fun x y => (node r z x y ⬝ᵥ u)^14
  have hv : ave (fun s => (s ⬝ᵥ u)^14) = wv (fun r z => (f r z + f r (-z))/2) := by
    change wv f = _
    unfold wv
    congr 1
    exact sum_congr rfl fun i _ => by simp only [neg_neg]; ring
  have hf (r z : ℝ) : (f r z + f r (-z))/2 = (1/(gap^2)^14) * ((((1 * (gap*u 2)^14 * ((1 / 1) * ((u 0)^2+(u 1)^2)^0)) * (r^0 * z^14) + (91 * (gap*u 2)^12 * ((152164623331986304599526290025 / 2) * ((u 0)^2+(u 1)^2)^1)) * (r^2 * z^12)) + ((1001 * (gap*u 2)^10 * ((69462217781295812613945222726405065585686222893421243501875 / 8) * ((u 0)^2+(u 1)^2)^2)) * (r^4 * z^10) + (3003 * (gap*u 2)^8 * ((17616153674158797947299203737539296125064026988791536192857297780740929027002096468828125 / 16) * ((u 0)^2+(u 1)^2)^3)) * (r^6 * z^8))) + (((3003 * (gap*u 2)^6 * ((18763887718707320639277128709157429537075838048354558095761424370515372972803540169267161222129827616975751884388671875 / 128) * ((u 0)^2+(u 1)^2)^4)) * (r^8 * z^6) + (1001 * (gap*u 2)^4 * ((5139359832529409824925644157586375906091686620448125733079263179841615883687453119076445066706369683938637738844281724865622108188397695840458984375 / 256) * ((u 0)^2+(u 1)^2)^5)) * (r^10 * z^4)) + ((91 * (gap*u 2)^2 * ((2867438761309385491180280969114824322219410566823712141459960070537120063792129495854724259857419293413845440505252693349422744307876135519395571519408593441708747050251708984375 / 1024) * ((u 0)^2+(u 1)^2)^6)) * (r^12 * z^2) + (1 * (gap*u 2)^0 * ((810313658221191479939374683042977093539242319841878082791649468274500430916673226397633841665899510475972959813919494796614150739426426514861251392916568812083955393873334071701115788082521612519708251953125 / 2048) * ((u 0)^2+(u 1)^2)^7)) * (r^14 * z^0)))) := by
    have he (x y : ℝ) :
        (node r z x y ⬝ᵥ u)^14 + (node r (-z) x y ⬝ᵥ u)^14 =
        (2/(gap^2)^14) * (((((1 * (z*(gap*u 2))^14) * r^0) * (x*u 0+y*u 1)^0 + ((91 * (z*(gap*u 2))^12) * r^2) * (x*u 0+y*u 1)^2) + (((1001 * (z*(gap*u 2))^10) * r^4) * (x*u 0+y*u 1)^4 + ((3003 * (z*(gap*u 2))^8) * r^6) * (x*u 0+y*u 1)^6)) + ((((3003 * (z*(gap*u 2))^6) * r^8) * (x*u 0+y*u 1)^8 + ((1001 * (z*(gap*u 2))^4) * r^10) * (x*u 0+y*u 1)^10) + (((91 * (z*(gap*u 2))^2) * r^12) * (x*u 0+y*u 1)^12 + ((1 * (z*(gap*u 2))^0) * r^14) * (x*u 0+y*u 1)^14))) := by
      rw [node_proj,node_proj,neg_mul,div_pow,div_pow,← pair7]
      ring
    unfold f
    rw [← wh_add]
    simp only [he,wh_add,wh_mul,horiz0,horiz1,horiz2,horiz3,horiz4,horiz5,horiz6,horiz7]
    ring
  rw [hv]
  simp only [hf,wv_add,wv_mul,vert0_7,vert1_6,vert2_5,vert3_4,vert4_3,vert5_2,vert6_1,vert7_0]
  simp only [gap,dotProduct,Fin.sum_univ_succ]
  norm_num
  ring

end ConvexDecic310.Plane
