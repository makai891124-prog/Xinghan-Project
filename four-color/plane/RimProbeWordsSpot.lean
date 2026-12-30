import RimProbeWordsTestFan

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy
variable {n : ℕ} {a b c : Hue} {u : List Hue} {P S : List Hue → Prop}
variable {V : Type} {R : V → V → Prop} {x : V} {p : Fin 5 → V}
variable {f : V → Hue} {K : Finset V} {w : Fin 5 → Hue} {s : Fin 5}

lemma fourWords.one_spot (h : Surjective w) (d : spot w s) :
    ¬spot w (nxt s) := by
  intro e
  let Q : Finset Hue := {w s, w (nxt s), w (nxt (nxt s))}
  have j : (Finset.univ : Finset Hue) ⊆ Q := by
    intro c _
    obtain ⟨i,rfl⟩ := h c
    rcases around_five s i with rfl|rfl|rfl|rfl|rfl
    · simp [Q]
    · simp [Q]
    · simp [Q]
    · rw [← (show w (nxt s) = w (nxt (nxt (nxt s))) from d)]
      simp [Q]
    rw [← (show w (nxt (nxt s)) = w (nxt (nxt (nxt (nxt s)))) from e)]
    simp [Q]
  have v := Finset.card_le_card j
  rw [show (Finset.univ : Finset Hue).card = 4 by decide] at v
  have k : Q.card ≤ 3 := by
    apply le_trans (Finset.card_insert_le ..)
    apply Nat.add_le_add_right
    apply le_trans (Finset.card_insert_le ..)
    simp
  omega

lemma five_list (e : u.length = 5) : ∃ w : Fin 5 → Hue, List.ofFn w = u := by
  let w : Fin u.length → Hue := u.get
  have t : List.ofFn w = u := List.ofFn_get u
  exact e ▸ (show ∃ v : Fin u.length → Hue, List.ofFn v = u from ⟨w,t⟩)

lemma proper_list (e : cleanLoop (List.ofFn w)) : goodWord w := by
  have p : List.ofFn w = [w 0,w 1,w 2,w 3,w 4] := rfl
  rw [p] at e
  simp only [cleanLoop,List.cons_append,List.nil_append,List.isChain_cons_cons] at e
  intro i
  match i with
  | 0 => exact e.1
  | 1 => exact e.2.1
  | 2 => exact e.2.2.1
  | 3 => exact e.2.2.2.1
  | 4 => exact e.2.2.2.2.1
end Frontier

end Xinghan.Plane
