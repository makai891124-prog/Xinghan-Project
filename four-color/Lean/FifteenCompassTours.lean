import FifteenCompassOrigin

/-!
位置可以反复出现。每次出现都用同一个标定。任意长回路上的符号积相同，恰好等价于所有经过同一个基点的三角回路上的符号积相同。
-/
namespace Xinghan.Marked.Compass

open Exchange DASMobius DASFoundations

variable {S : Type} {s : List S} {r a b c i j : S} {n : Nat}
variable {w v g : S → S → Bool} {f d : S → Bool}

def step (h : 0 < n) (i : Fin n) : Fin n := ⟨(i.val+1)%n,Nat.mod_lt _ h⟩

def circuit (h : 0 < n) (p : Fin n → S) (w : S → S → Bool) : Z2Bundle n :=
  fun i => spin (w (p i) (p (step h i)))

def Inside (s : List S) (p : Fin n → S) := ∀ i, p i ∈ s

def SameTours (s : List S) (w v : S → S → Bool) :=
  ∀ n, ∀ h : 0 < n, ∀ p : Fin n → S, Inside s p →
    holonomy (circuit h p w) = holonomy (circuit h p v)

theorem all_steps (h : 0 < n) {p : Fin n → S} (m : Inside s p)
    (t : ∀ i ∈ s, ∀ j ∈ s, reframe f w i j = v i j) :
    gaugeAct h (fun i => spin (f (p i))) (circuit h p w) = circuit h p v := by
  funext i
  rw [gaugeAct,circuit,circuit,← t _ (m i) _ (m (step h i)),reframe,spin_xor,spin_xor]
  rfl

theorem all_tours (k : Aligned s w v) : SameTours s w v := by
  obtain ⟨f,t⟩ := k
  intro n h p m
  rw [← all_steps h m t,w1_gauge_invariant]

def tri (a b c : S) (i : Fin 3) := if i.val = 0 then a else if i.val = 1 then b else c

theorem tiny (a b c : S) (w : S → S → Bool) :
    holonomy (circuit (by decide : 0 < 3) (tri a b c) w) = spin (turn w a b c) := by
  rw [turn,spin_xor,spin_xor]
  rfl

theorem tri_in (a' : a ∈ s) (b' : b ∈ s) (c' : c ∈ s) : Inside s (tri a b c) := by
  intro i
  simp only [tri]
  split
  · exact a'
  split
  · exact b'
  exact c'

theorem enough (q : Alt w) (p : Alt v) (hr : r ∈ s) :
    SameTours s w v ↔ Aligned s w v := by
  refine ⟨fun h => (frame_test q p hr).2 ?_, all_tours⟩
  intro i a j b
  have z := h 3 (by decide) _ (tri_in hr a b)
  rw [tiny,tiny,spin_inj] at z
  exact z

theorem all_iff (q : Alt w) (p : Alt v) (hr : r ∈ s) :
    SameTours s w v ↔ ∀ i ∈ s, ∀ j ∈ s, turn w r i j = turn v r i j :=
  (enough q p hr).trans (frame_test q p hr)

end Xinghan.Marked.Compass
