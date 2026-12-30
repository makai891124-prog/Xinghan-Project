import JoinRead

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}


lemma selected_perfect (t : Tait G a) : Perfect G (selected a) where
  both x := by simp only [selected,t.crosses]
  one x := (read_rule _ _ _ (t.positive _) (t.positive _) (t.positive _) (t.balance x)).1

lemma extract (t : Tait G a) : Sheet G (selected a) (sameBit G a) (phase G a) where
  across x := by
    simp only [sameBit,selected,phase,t.crosses]
    exact read_cross _ _ _
  turn x := (read_rule _ _ _ (t.positive _) (t.positive _) (t.positive _) (t.balance x)).2

lemma recover_edges (t : Tait G a) : edgeColors (selected a) (phase G a) = a := by
  funext x
  exact read_paint _ _ (t.positive _)

variable [Fintype D]

lemma Sheet.parity (h : G.Plain) (p : Both G M) (q : Both G H) (t : Sheet G M H z) :
    Parity G H := by
  refine ⟨q,(lap_iff G.faceI H).mp ?_⟩
  apply by_labels (fun x b => b ^^ z x)
  · intro x i j e
    generalize z x = b at e
    cases i <;> cases j <;> cases b <;> first | rfl | contradiction
  intro x b
  rw [onArc,t.around h p]
  cases b <;> cases z x <;> cases H x <;> rfl

theorem write_cover (h : G.Plain) (t : Tait G a) :
    Cover G (selected a) (sameBit G a) := by
  have p := selected_perfect t
  have q : Both G (sameBit G a) := by
    intro x
    rw [sameBit,sameBit,p.both,G.plain_eq h]
    cases phase G a x <;> cases phase G a (G.edge x) <;> rfl
  refine ⟨p,(extract t).parity h p.both q,?_⟩
  intro x d
  exact (Bool.and_eq_true_iff.mp d).1

end Pairing

end Xinghan.Plane
