import FifteenFlatMoments

/-!
取等时所有线性读数或者不变，或者黑白各半。用整数的带号和，逐个加入坐标条件，不在二元域里除以二。
-/
namespace Xinghan.Marked.Flat

open Sector
variable {ι : Type}

/-- Signed reading of a parity on a coordinate cylinder centered at u. -/
def channel (u : Mask ι) (fix w : List ι) (x : Mask ι) : Int :=
  if fix.all (fun i => decide (x i=u i)) then
    if linear w x=linear w u then 1 else -1
  else 0

def average (s : Table ι) (u : Mask ι) (fix w : List ι) : Int :=
  (s.map (channel u fix w)).sum

theorem empty_channel (s : Table ι) (u : Mask ι) (w : List ι) :
    average s u [] w = if linear w u then
      ((side s w true).length:Int)-(side s w false).length
    else ((side s w false).length:Int)-(side s w true).length := by
  induction s with
  | nil => simp [average,side]
  | cons a s ih =>
    have r : average (a::s) u [] w=channel u [] w a+average s u [] w := by
      simp [average]
    rw [r,ih]
    cases h : linear w u <;> cases p : linear w a <;> simp [side,channel,h,p] <;> omega

theorem channel_split (u x : Mask ι) (i : ι) (fix w : List ι) :
    2*channel u (i::fix) w x = channel u fix w x + channel u fix (i::w) x := by
  have join (y : Mask ι) : linear (i::w) y=(y i ^^ linear w y) := rfl
  simp only [channel,join,List.all_cons]
  have terms (r a b c d : Bool) :
      2*(if (decide (a=b) && r)=true then (if c=d then (1:Int) else -1) else 0)=
        (if r then (if c=d then (1:Int) else -1) else 0) +
        (if r then (if (a ^^ c)=(b ^^ d) then (1:Int) else -1) else 0) := by
    cases r <;> cases a <;> cases b <;> cases c <;> cases d <;> decide
  exact terms _ _ _ _ _

theorem split (s : Table ι) (u : Mask ι) (i : ι) (fix w : List ι) :
    2*average s u (i::fix) w =
      average s u fix w+average s u fix (i::w) := by
  unfold average
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons,Int.mul_add,ih,channel_split];omega


def fourth (x y z : Mask ι) := plus x (plus y z)

theorem four_parity (x y z : Mask ι) (w : List ι) :
    linear w (fourth x y z) = (linear w x ^^ linear w y ^^ linear w z) := by
  unfold linear fourth plus
  rw [add,add,Bool.xor_assoc]

theorem on_side {s : Table ι} {w b} (h : side s w b=[]) {x} (u : x ∈ s) :
    linear w x=(!b) := by
  have r := List.filter_eq_nil_iff.mp h x u
  simp at r
  cases b <;> simp_all

theorem same_effect {s : Table ι} (a : uniform s) {x y z}
    (u : x ∈ s) (v : y ∈ s) (p : z ∈ s) (w : List ι) :
    average s x [] w=average s (fourth x y z) [] w := by
  rw [empty_channel,empty_channel,four_parity]
  rcases a w with l|l|l
  · simp [on_side l u,on_side l v,on_side l p]
  · simp [on_side l u,on_side l v,on_side l p]
  simp [l]

theorem agree {s : Table ι} (a : uniform s) {x y z}
    (u : x ∈ s) (v : y ∈ s) (p : z ∈ s) (fix w : List ι) :
    average s x fix w=average s (fourth x y z) fix w := by
  induction fix generalizing w with
  | nil => exact same_effect a u v p w
  | cons i l ih =>
    have f := split s x i l w
    have g := split s (fourth x y z) i l w
    rw [ih w,ih (i::w)] at f
    omega


def subset (s : Table ι) (x : Mask ι) (l : List ι) :=
  s.filter fun y => l.all fun i => decide (y i=x i)

theorem count (s : Table ι) (x : Mask ι) (l : List ι) :
    average s x l []=((subset s x l).length:Int) := by
  unfold average subset
  induction s with
  | nil => simp
  | cons a s ih =>
    by_cases h : (l.all fun i => decide (a i=x i))=true
    · rw [List.filter_cons,ite_eq_left h,List.length_cons,List.map_cons,List.sum_cons,ih]
      simp [channel,h,linear,parity,Int.add_comm]
    rw [List.filter_cons,ite_eq_right h,List.map_cons,List.sum_cons,ih]
    simp [channel,h]

theorem capture (s : Table ι) (x : Mask ι) (h : x∉s) :
    ∃ l : List ι, subset s x l=[] := by
  induction s with
  | nil => exact ⟨[],rfl⟩
  | cons y s ih =>
    simp only [List.mem_cons,not_or] at h
    obtain ⟨e,p⟩ := h
    obtain ⟨l,r⟩ := ih p
    obtain ⟨i,t⟩ : ∃ i, y i≠x i := by
      apply Classical.byContradiction
      intro n
      exact e (funext fun i => Eq.symm (Classical.byContradiction (fun m => n ⟨i,m⟩)))
    refine ⟨i::l,List.filter_eq_nil_iff.mpr ?_⟩
    intro a v
    rcases List.mem_cons.mp v with rfl|v
    · simp [t]
    have := List.filter_eq_nil_iff.mp r a v
    simp [this]

def affine (s : Table ι) :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, fourth x y z ∈ s
theorem closed {s : Table ι} (a : uniform s) : affine s := by
  intro x u y v z p
  apply Classical.byContradiction
  intro h
  obtain ⟨l,r⟩ := capture s _ h
  have f := agree a u v p l []
  rw [count,count,r] at f
  have t : x ∈ subset s x l := List.mem_filter.mpr ⟨u,by simp⟩
  have := List.length_pos_of_mem t
  rw [List.length_nil] at f;omega

theorem rigid {s : Table ι} {d : Nat} (f : s.Nodup) (h : dark s d)
    (p : s.length=2^(d+1)) : affine s := closed (balanced f h p)

end Xinghan.Marked.Flat
