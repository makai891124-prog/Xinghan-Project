import FifteenCompassParity

/-!
已知三角回路为负，最多再读两个原始位置即可选出亮点。所有回路都为正时，基点所在的那一行足以裁决有没有亮点。
-/
namespace Xinghan.Marked.Compass

open Exchange

variable {S : Type} {s : List S} {r i j : S}
variable {w : S → S → Bool}

def askTwo (w : S → S → Bool) (r i j : S) : S × S :=
  if w r i then (r,i) else if w i j then (i,j) else (j,r)

theorem two (a : r ∈ s) (b : i ∈ s) (c : j ∈ s) (m : turn w r i j = true) :
    let y := askTwo w r i j
    y.1 ∈ s ∧ y.2 ∈ s ∧ w y.1 y.2 = true := by
  dsimp only [askTwo]
  by_cases hi : w r i = true
  · simp [hi,a,b]
  by_cases hj : w i j = true
  · simp [hi,hj,b,c]
  have z : w j r = true := by simpa [turn,hi,hj] using m
  simp [hi,hj,z,a,c]

theorem restore (q : Alt w) (r i j : S) :
    w i j = ((w r i ^^ turn w r i j) ^^ w r j) := by
  rw [turn,q.symm j r]
  simp only [Bool.xor_left_comm,Bool.xor_comm,xcancel]

theorem quiet (q : Alt w) (flat : ∀ i ∈ s, ∀ j ∈ s, turn w r i j = false)
    (m : r ∈ s) :
    (∃ i ∈ s, ∃ j ∈ s, w i j = true) ↔ ∃ j ∈ s, w r j = true := by
  constructor
  · rintro ⟨a,ha,b,hb,e⟩
    rw [restore q r,flat a ha b hb] at e
    by_cases k : w r a = true
    · exact ⟨a,ha,k⟩
    exact ⟨b,hb,by simpa [k] using e⟩
  rintro ⟨b,hb,e⟩
  exact ⟨r,m,b,hb,e⟩

def markHere (z : Exhibit) := askTwo (selected z) 0 1 2

theorem two_actual {z : Exhibit} (p : Prepared z)
    (neg : odd (triple (selected z)) = true) :
    let hit := markHere z
    LiveFilm (blankSeats++threeSeats) z.rows (mark threeSeats hit.1 hit.2) ∧
    ∃ f, Proper Sixteen.web f := by
  have e := two (show 0 ∈ threeSeats by decide) (show 1 ∈ threeSeats by decide)
    (show 2 ∈ threeSeats by decide) ((fundamental (select_alt z)).trans neg)
  exact has_mark p e.1 e.2.1 e.2.2

end Xinghan.Marked.Compass
