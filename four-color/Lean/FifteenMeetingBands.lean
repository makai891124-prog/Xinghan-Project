import FifteenMeetingOdd

/-!
只沿居中边把点归组。若两条偏移边连接同一对组，记为同类。任意各组内不变的标记，其沿边差在每类中相同。
-/
namespace Xinghan.Marked.Meeting

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)
open MovingOrigin (Place Chart)

variable {S : Type} {G : Graph S} {p q f r : S → Bool} {fs : List (Face S)}
variable {v w : S → S → Bool} {i j k a b : S} {s : List S}

def block (G : Graph S) (v : S → S → Bool) :=
  Compass.Reach (Middle G v) (fun _ _ => false)

def Constant (G : Graph S) (v : S → S → Bool) (f : S → Bool) :=
  ∀ i j, Middle G v i j → f i=f j

theorem along (t : Constant G v f) (e : block G v i j) : f i=f j := by
  obtain ⟨_,h⟩ := e
  induction h with
  | stay => rfl
  | next _ m ih => exact ih.trans (t _ _ m)

theorem by_block (t : Constant G v f) (e : block G v i = block G v j) : f i=f j := by
  apply along t
  rw [e]; exact ⟨_,.stay j⟩

theorem blocks (u : Symmetric G v) (h : Middle G v i j) : block G v i = block G v j :=
  Compass.reach_id (mid_ways u) h

theorem p_fixed (t : Split G v p) : Constant G v p :=
  fun _ _ e => (alike t e.1).mp e.2

theorem spans_two (t : Split G v p) (e : Side G v i j) :
    block G v i ≠ block G v j := fun h =>
  (unlike t e.1).mp e.2 (by_block (p_fixed t) h)

def Band (G : Graph S) (v : S → S → Bool) (i j a b : S) :=
  (block G v i = block G v a ∧ block G v j = block G v b) ∨
  (block G v i = block G v b ∧ block G v j = block G v a)

theorem reflexive (G : Graph S) (v : S → S → Bool) (i j : S) :
    Band G v i j i j := .inl ⟨rfl,rfl⟩

theorem sym (h : Band G v i j a b) : Band G v a b i j := by
  rcases h with ⟨m,n⟩|⟨m,n⟩
  · exact .inl ⟨m.symm,n.symm⟩
  exact .inr ⟨n.symm,m.symm⟩

theorem chain {c d : S} (h : Band G v i j a b) (t : Band G v a b c d) :
    Band G v i j c d := by
  rcases h with ⟨m,n⟩|⟨m,n⟩ <;> rcases t with ⟨p,q⟩|⟨p,q⟩ <;>
    simp only [Band,m,n,p,q] <;> simp

theorem together (t : Constant G v f) (h : Band G v i j a b) :
    (f i ^^ f j) = (f a ^^ f b) := by
  rcases h with ⟨m,n⟩|⟨m,n⟩ <;> rw [by_block t m,by_block t n]
  exact Bool.xor_comm _ _

end Xinghan.Marked.Meeting
