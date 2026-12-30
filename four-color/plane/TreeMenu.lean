import TreeReadings

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

theorem report_count (T : Shape) (a : Digit) : (reports T a).card = 2^deg T := by
  induction T generalizing a with
  | leaf => simp [reports,deg]
  | fork l r il ir =>
    have dis : Disjoint (weld (reports l (a+1)) (reports r (a-1)))
        (weld (reports l (a+2)) (reports r (a-2))) := by
      rw [Finset.disjoint_left]
      intro x i j
      obtain ⟨p,h,q,_,rfl⟩ := in_weld.mp i
      obtain ⟨v,k,w,_,e⟩ := in_weld.mp j
      have d := List.append_inj_left e ((reports_len k).trans (reports_len h).symm)
      subst v
      exact (show (1 : Digit) ≠ 2 by decide) (add_left_cancel (run_unique (reports_run h) (reports_run k)))
    have f (a b : Digit) : (weld (reports l a) (reports r b)).card = 2^(deg l + deg r) := by
      rw [weld_size (deg l+1) (fun _ k => reports_len k),il,ir,pow_add]
    rw [reports,Finset.card_union_of_disjoint dis,f,f,deg,
      show deg l + 1 + deg r = deg l + deg r + 1 by omega,pow_succ,Nat.mul_two]

def menu (T : Shape) := Finset.univ.biUnion (reports T)

lemma reads (p : x ∈ menu T) : parses T x := by
  obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp p
  exact parses_run.mpr ⟨i,reports_run h⟩

theorem menu_size (T : Shape) : (menu T).card = 3 * 2^deg T := by
  have d : Set.PairwiseDisjoint (↑(Finset.univ : Finset Digit)) (reports T) := by
    intro i _ j _ v
    change Disjoint (reports T i) (reports T j)
    rw [Finset.disjoint_left]
    exact fun _ g h => v (run_unique (reports_run g) (reports_run h))
  rw [menu,Finset.card_biUnion d,Finset.sum_const_nat (fun i _ => report_count T i),
    Finset.card_univ,Fintype.card_fin]

def scripts : ℕ → Finset (List Digit)
  | 0 => {[]}
  | n+1 => ((Finset.univ : Finset Digit) ×ˢ scripts n).image (fun v => v.1 :: v.2)

lemma script_size (n : ℕ) : (scripts n).card = 3^n := by
  induction n with
  | zero => simp [scripts]
  | succ n ih =>
    have i : Injective (fun v : Digit × List Digit => v.1 :: v.2) := by
      intro a b h
      exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
    rw [scripts,Finset.card_image_of_injective _ i,Finset.card_product,
      Finset.card_univ,Fintype.card_fin,ih,pow_succ']

lemma fits_script (s : x.length = n) : x ∈ scripts n := by
  subst n
  induction x with
  | nil => simp [scripts]
  | cons a x h =>
    exact Finset.mem_image.mpr ⟨(a,x),Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

lemma all_listed (T : Shape) : menu T ⊆ scripts (deg T+1) := by
  intro v h
  obtain ⟨_,_,f⟩ := Finset.mem_biUnion.mp h
  exact fits_script (reports_len f)

end Canopy

end Xinghan.Plane
