import FifteenCompassArea

/-!
只需保留所有回路积时，先把原点那一行清零再分解，项数恰为最少。任意基点结果相同。与保留原始格值相差至多一项。
-/
namespace Xinghan.Marked.Compass

open Exchange DASMobius DASFoundations

variable {S : Type} {s : List S} {r a b c i j : S} {n : Nat}
variable {w v g : S → S → Bool} {f d : S → Bool}
variable {l : List (Layer S)}
variable [DecidableEq S]

def save (r : S) (s : List S) (w : S → S → Bool) := decompose s (turn w r)

theorem save_raw (q : Alt w) (r : S) :
    Realizes s (turn w r) (save r s w) := (shortest (turn_alt q r)).1

theorem cycle_match (q : Alt w) (r : S) : SameTours s w (sum (save r s w)) := by
  have h : SameTours s w (turn w r) := all_tours (aligned_turn q s r)
  intro n k f u
  exact (h n k f u).trans (fits_tours (save_raw q r) n k f u)

theorem cycle_least (q : Alt w) (hr : r ∈ s) (a : SameTours s w (sum l)) :
    (save r s w).length ≤ l.length := by
  have m := (shortest (turn_alt q r)).2.2 _ (projected q hr a)
  rwa [translate_count] at m

theorem independent (q : Alt w) (ha : a ∈ s) (hb : b ∈ s) :
    (save a s w).length = (save b s w).length :=
  Nat.le_antisymm (cycle_least q ha (cycle_match q b)) (cycle_least q hb (cycle_match q a))

theorem compare (q : Alt w) (p : Alt v) (hr : r ∈ s) (h : SameTours s w v) :
    (save r s w).length = (save r s v).length := by
  apply Nat.le_antisymm
  · apply cycle_least q hr
    exact fun n k f u => (h n k f u).trans (cycle_match p r n k f u)
  · apply cycle_least p hr
    exact fun n k f u => (h n k f u).symm.trans (cycle_match q r n k f u)

theorem add_back (q : Alt w) (s : List S) (r : S) :
    Realizes s w (((fun _ => true),w r)::save r s w) := by
  intro i m j n
  rw [sum,← save_raw q r i m j n,centered q,trim]
  simp [Bool.xor_left_comm]

theorem gap (q : Alt w) (hr : r ∈ s) :
    (save r s w).length ≤ (decompose s w).length ∧
    (decompose s w).length ≤ (save r s w).length+1 := by
  have t := (shortest (s := s) q)
  exact ⟨cycle_least q hr (fits_tours t.1),t.2.2 _ (add_back q s r)⟩

end Xinghan.Marked.Compass
