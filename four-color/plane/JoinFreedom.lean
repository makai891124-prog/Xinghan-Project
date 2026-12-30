import JoinWrite

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}


def origin (G : Hypermap D) : Parts G.glink → D := surjInv (block_surj G.glink)

lemma origin_part (u : Parts G.glink) :
    block G.glink (origin G u) = u := surjInv_eq (block_surj G.glink) _

def samples (G : Hypermap D) (z : D → Bool) (u : Parts G.glink) := z (origin G u)

lemma jump (v u w : Bool) : ((v ^^ u) ^^ w) = ((v ^^ w) ^^ u) := by
  cases v <;> cases u <;> cases w <;> rfl

lemma Sheet.slide [Finite D] (t : Sheet G M H z) (r : Parts G.glink → Bool) :
    Sheet G M H (fun x => z x ^^ r (block G.glink x)) := by
  constructor
  · intro x
    have e := (block_eq G.glinkC _ _).mpr (connect_of_rel (G.glinkE x))
    rw [t.across,←e,jump _ (!H x),jump _ (!M x)]
  intro x
  have e := (block_eq G.glinkC _ _).mpr (connect_of_rel (G.glinkN x))
  rw [t.turn,←e,jump _ (!M (G.node x))]

variable [Fintype D]

lemma Sheet.agree (h : G.Plain) (p : Both G M) (t : Sheet G M H z) (w : Sheet G M H s)
    {x y : D} (hy : G.gcomp x y) (e : z x = s x) : z y = s y := by
  induction hy with
  | refl => exact e
  | tail _ link ih =>
    rcases link with rfl|rfl|rfl
    · rw [t.across,w.across,ih]
    · rw [t.turn,w.turn,ih]
    · rw [t.around h p,w.around h p,ih]

lemma Sheet.unique (h : G.Plain) (p : Both G M) (t : Sheet G M H z) (w : Sheet G M H s)
    (e : samples G z = samples G s) : z = s := by
  funext x
  have hy := (block_eq G.glinkC _ _).mp (origin_part (block G.glink x))
  exact t.agree h p w hy (congrFun e _)

theorem Cover.prescribe (h : G.PlainCubic) (hp : G.Planar) (c : Cover G M H)
    (r : Parts G.glink → Bool) : ∃ z, Sheet G M H z ∧ samples G z = r := by
  obtain ⟨z,t⟩ := c.sheet h hp
  refine ⟨_,t.slide (fun u => samples G z u ^^ r u),?_⟩
  funext u
  simp only [samples,origin_part]
  cases z (origin G u) <;> cases r u <;> rfl

end Pairing

end Xinghan.Plane
