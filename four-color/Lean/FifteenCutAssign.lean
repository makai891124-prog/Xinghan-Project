import FifteenCutRange

/-!
点数不动，只决定放在本列的圈边还是横档。选到两点或三点时，所在列能同时钉死进入的数。
-/
namespace Xinghan.Marked.Cut

open Wheel

def choose (p i : Nat) : Letter :=
  if p=0 then (0,0)
  else if p=1 then (if i=2 then (0,1) else (1,0))
  else if p=2 then (if i=0 then (2,0) else (1,1))
  else (2,1)

theorem selected {p i : Nat} (h : i≤2) (a : 1≤i+p) (b : i+p≤3) :
    let l := choose p i
    l.1+l.2=p ∧ advance l.2 (l.1+i)=some (i+p-1) ∧
      (2≤p → ∀ j k, advance l.2 (l.1+j)=some k → j=i) := by
  have law (r m v : Nat) : advance r m=some v ↔ m≤2 ∧ legal r (2-m) v := by
    rw [rule]
    constructor
    · rintro ⟨u,t,c⟩
      exact ⟨by omega,by rw [show 2-m=u by omega];exact c⟩
    exact fun h => ⟨_,by omega,h.2⟩
  unfold choose
  dsimp only
  repeat' split
  all_goals simp only [law,legal]
  all_goals refine ⟨by omega,by omega,?_⟩
  all_goals intro z j k u;omega

def lay : List Nat → Nat → Strip
  | [],_ => []
  | p::s,i => choose p i :: lay s (i+p-1)

theorem assigned {s : List Nat} {i : Nat} (a : lower s i) :
    bill (lay s i)=s ∧ ∃ j, flow (lay s i) i=some j := by
  induction s generalizing i with
  | nil => exact ⟨rfl,_,rfl⟩
  | cons p s ih =>
    obtain ⟨w,l,t⟩ := first a
    obtain ⟨e,b,_⟩ := selected (empty_level _ a) w l
    obtain ⟨f,v,g⟩ := ih t
    rw [lay]
    refine ⟨by simp [bill,e] at f ⊢;exact f,v,?_⟩
    have goal (k : Letter) (u : advance k.2 (k.1+i)=some (i+p-1)) :
        flow (k::lay s (i+p-1)) i=some v := by
      obtain ⟨d,r⟩ := k
      rw [flow,u]
      exact g
    exact goal _ b


theorem locked {s : List Nat} {i} (h : lower s i) (large : ∃ a∈s, 2≤a)
    {j v} (q : flow (lay s i) j=some v) : j=i := by
  induction s generalizing i j with
  | nil => simp at large
  | cons p s ih =>
    obtain ⟨w,l,t⟩ := first h
    obtain ⟨g,b,c⟩ := selected (empty_level _ h) w l
    have step (u : Letter) (ls : Strip) (m : flow (u::ls) j=some v) :
        ∃ z, advance u.2 (u.1+j)=some z ∧ flow ls z=some v := by
      obtain ⟨d,r⟩ := u
      rw [flow] at m
      cases a : advance r (d+j) <;> simp_all only [Option.bind_none,Option.bind_some,
        reduceCtorEq,Option.some.injEq,exists_eq_left']
    rw [lay] at q
    obtain ⟨z,a,e⟩ := step _ _ q
    obtain ⟨m,k,r⟩ := large
    rcases List.mem_cons.mp k with rfl|k
    · exact c r _ _ a
    have aa := ih t ⟨_,k,r⟩ e
    obtain ⟨u,o,y⟩ := (rule _ _ _).mp a
    unfold legal at y
    omega

theorem point_indicator {w : Strip} {i : Nat} (h : i≤2)
    (a : flow w i=some i) (t : ∀ j, flow w j=some j → j=i) : solo w=1 := by
  have f (j : Nat) : back w j=decide (j=i) := by
    apply Bool.eq_iff_iff.mpr
    rw [back,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨t j,fun e => by rw [e];exact a⟩
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp [solo,fixed,f]

theorem forced {s : List Nat} {i} (h : lower s i) (zero : height s=0)
    (large : ∃ a∈s, 2≤a) : solo (lay s i)=1 := by
  obtain ⟨k,j,g⟩ := assigned h
  have p := displacement g
  rw [←bill_shift,k,zero] at p
  exact point_indicator (empty_level s h) (by rw [g];congr 1;omega)
    (fun _ a => locked h large a)

end Xinghan.Marked.Cut
