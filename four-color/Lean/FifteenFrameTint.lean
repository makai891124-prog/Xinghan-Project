import FifteenFrameReversal

/-!
八个方向的三列重建与相邻约束。方向和词确定以后无需预置着色，在原来的共同实边上生成两套配色。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Compass
open Q Edge
variable {n : Nat}

def atCore (f : Face) (e : Core) := core (move f e)
def value (s : State n) (e : Edge n) := atCore s.1 (old s.2 e)
def send (f : Face) (x : Q) : Pair :=
  if x=0 then (0,0) else atCore f (port x)
def form (s : State n) (e h : Edge n) := read s (e,h)

theorem charting (s : State n) (e h : Edge n) : form s e h=j (value s e) (value s h) := rfl

theorem linear (f : Face) (x y : Q) :
    send f (x+y)=sumPair (send f x) (send f y) := by
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> revert f <;> decide

theorem transmit (f : Face) (w : Word n) (i : Fin n) {e : Edge n}
    (h : Belongs i e) : value (f,w) (rotate e)=send f (cast w e).1 := by
  cases h with
  | input p =>
    rw [entry_value]
    unfold entryAt
    split
    · cases p <;> rfl
    simp only [rotate,value,old]
    generalize w _ = x
    cases p <;> cases x <;> rfl
  | localEdge k =>
    have a : ∀ (x : Bool) (t : Slot), atCore f (returnTo x t)=send f (output x t) := by
      revert f;decide
    exact a _ _

set_option maxHeartbeats 1000000 in
theorem agrees (s : State n) {u} (h : u∈web n) :
    Span.balanced (onStar (value s) u) := by
  rcases s with ⟨f,w⟩
  rcases List.mem_append.mp h with k|k
  · obtain ⟨v,m,rfl⟩ := List.mem_map.mp k
    change atCore f v.2.2=sumPair (atCore f v.1) (atCore f v.2.1)
    have z : ∀ a : Face, ∀ t ∈ base23,
        atCore a t.2.2=sumPair (atCore a t.1) (atCore a t.2.1) := by decide
    rcases List.mem_append.mp m with j|j
    · exact z _ _ j
    split at j
    · obtain rfl := List.mem_singleton.mp j
      revert f;decide
    contradiction
  obtain ⟨t,g,rfl⟩ := List.mem_map.mp k
  obtain ⟨i,_,p⟩ := List.mem_flatMap.mp g
  have z := same_ring p
  have a := inner_balance w i p
  simp only [Span.balanced,onStar] at a ⊢
  rw [transmit f w i z.1,transmit f w i z.2.1,transmit f w i z.2.2,a]
  exact linear _ _ _

theorem all_rows (s : State n) : Span.parity (form s) (web n) := by
  intro t g a
  have h := agrees s g
  simp only [Span.balanced,onStar] at h
  simp only [charting,h,left_add]

def pre (n : Nat) (f : Face) (i : Core) := Edge.central (n:=n) (back f i)

theorem cancel (s : State n) (i : Core) : value s (pre n s.1 i)=core i := by
  simp [value,atCore,old,pre,(invert s.1 i).1]

def tone (f : Face) (v : Bool) (i : Core) := phase (side v (atCore f i))
def sample (s : State n) (v : Bool) (e : Edge n) := tone s.1 v (old s.2 e)

theorem projected (s : State n) (v : Bool) (e : Edge n) :
    project3 (form s) (pre n s.1 (third v)) (pre n s.1 (Span.second v)) (pre n s.1 4) e =
      side v (value s e) := by
  simp only [project3,charting,cancel,formula]

theorem paints (s : State n) (v : Bool) : Proper (web n) (sample s v) := by
  have a : sample s v =
      ink3 (form s) (pre n s.1 (third v)) (pre n s.1 (Span.second v)) (pre n s.1 4) := by
    funext e
    simp only [ink3,projected];rfl
  rw [a]
  apply read3 (all_rows s)
  intro e
  apply (uneven_iff _ _ _).mpr
  change project3 (form s) _ _ _ e ≠ 0
  rw [projected]
  have h := cast_live s.2 (central (move s.1 (old s.2 e)))
  cases v
  · exact h.1
  exact h.2

end Xinghan.Marked.Contact.Span.Echo.Compass
