import JoinWrite

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}


lemma selected_colors (M z : D → Bool) : selected (edgeColors M z) = M := by
  funext x
  rw [selected,edgeColors]
  cases M x <;> cases z x <;> rfl

lemma phase_rule {m n k : Bool} (h : oneOf m n k) (b : Bool) :
    flag (paint m b) (paint n (b ^^ (! n))) = b := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> cases b <;> rfl

lemma phase_colors (p : Perfect G M) (t : Sheet G M H z) :
    phase G (edgeColors M z) = z := by
  funext x
  rw [phase,edgeColors,edgeColors,t.turn]
  exact phase_rule (p.one x) _

lemma bits_rule : ∀ i j b : Bool, (j = true → i = true) →
    (i && (b == ((b ^^ (!i)) ^^ (!j)))) = j := by decide

lemma bits_colors [Fintype D] (p : Cover G M H) (t : Sheet G M H z) :
    sameBit G (edgeColors M z) = H := by
  funext x
  rw [sameBit,selected_colors,phase_colors p.matchG t,t.across]
  exact bits_rule _ _ _ (p.sub x)

end Pairing

end Xinghan.Plane
