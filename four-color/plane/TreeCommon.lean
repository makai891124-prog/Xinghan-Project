import TreeMenu

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

theorem run_reports (k : Run T x a) : x ∈ reports T a := by
  induction k with
  | tip u => simp [reports]
  | @join l r p q x y _ _ n il ir =>
    obtain ⟨f,h,g⟩ := gate_distinct x y n
    have k : ∀ d : Digit, d ≠ 0 → d = 1 ∨ d = 2 := by decide
    rw [reports,Finset.mem_union,in_weld,in_weld]
    rcases k _ f with e|e <;> rw [e] at h g
    · left
      rw [h,g]
      exact ⟨_,il,_,ir,rfl⟩
    right
    rw [h,g]
    exact ⟨_,il,_,ir,rfl⟩

lemma menu_iff : x ∈ menu T ↔ parses T x := by
  refine ⟨reads,?_⟩
  intro e
  obtain ⟨a,h⟩ := parses_run.mp e
  exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,run_reports h⟩

def audience (G : Finset Shape) (x : List Digit) := (G.filter (fun t => x ∈ menu t)).card

def overlap (T U : Shape) : ℕ := (menu T ∩ menu U).card

lemma overlap_iff : 0 < overlap T U ↔ shared T U := by
  simp only [overlap,Finset.card_pos,Finset.Nonempty,Finset.mem_inter,menu_iff,shared]

def pairs (G : Finset Shape) :=
  (G ×ˢ G).filter (fun a => shared a.1 a.2)

lemma pair_accepted (h : uniform G m) : (pairs G).card ≤ (accepted (m+1)).card := by
  have f ⦃p : Shape × Shape⦄ (k : p ∈ pairs G) :
      deg p.1 = deg p.2 ∧ deg p.1 = m ∧ shared p.1 p.2 := by
    obtain ⟨d,e⟩ := Finset.mem_filter.mp k
    have a := h _ (Finset.mem_product.mp d).1
    exact ⟨a.trans (h _ (Finset.mem_product.mp d).2).symm,a,e⟩
  apply Finset.card_le_card_of_injOn (fun a => paired a.1 a.2)
  · intro p k
    obtain ⟨a,b,c⟩ := f k
    exact accepted_iff.mpr ⟨(paired_len a).trans (congrArg (· + 1) b),_,_,a,c,rfl⟩
  intro p k q l v
  obtain ⟨a,b⟩ := paired_unique (f k).1 (f l).1 v
  exact Prod.ext a b

end Canopy

end Xinghan.Plane
