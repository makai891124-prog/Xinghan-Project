import JoinSelect
import JoinHome

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}

open Fin.CommRing
variable {f g u v a₁ b₁ : D → Bit} {x y : D}

variable [Fintype D]


def markedEnd (G : Hypermap D) (H : D → Bool) (x : D) : Bit :=
  if x = flagAt G (side G x) then bit (H x) else 0

lemma end_sum (h : G.Plain) (r : Both G H) (x : D) :
    markedEnd G H x + markedEnd G H (G.edge x) = bit (H x) := by
  rw [markedEnd,markedEnd,same_side,r]
  have n := (G.plainP.mp h _ (Set.mem_univ x)).2
  rcases two_flags h (side_flag G (side G x)).symm with e|e
  · rw [e,ite_eq_left rfl,ite_eq_right n,add_zero]
  · rw [e,ite_eq_left rfl,ite_eq_right (Ne.symm n),zero_add]

lemma node_mark (a d : Bool) : 1 = bit a + bit (a ^^ (!d)) + bit d := by
  cases a <;> cases d <;> rfl

theorem Cover.send (h : G.Plain) (hp : G.Planar) (c : Cover G M H) :
    Sent G M (fun _ => 1) := by
  obtain ⟨s,t⟩ := (putNode c.joinG.both).integrate hp (c.joinG.flat h)
  refine ⟨fun x => bit (s x),markedEnd G H,?_,?_⟩
  · intro x d
    have e : H x = false := by
      cases e' : H x with
      | false => rfl
      | true => exact False.elim (Bool.noConfusion (d.symm.trans (c.sub x e')))
    simp only [markedEnd,e,show bit false = 0 from rfl,ite_self]
  intro x
  have e : s (G.face x) = (s x ^^ (! H x)) := t.face x
  dsimp only
  rw [e,end_sum h c.joinG.both]
  exact node_mark _ _

theorem fixed_iff (h : G.Plain) (hp : G.Planar) (p : Perfect G M) :
    (∃ H, Cover G M H) ↔ Quiet G M (fun _ => 1) := by
  rw [←sent_iff h]
  exact ⟨fun ⟨_,c⟩ => c.send h hp, fun w => w.select h p⟩

end Pairing

end Xinghan.Plane
