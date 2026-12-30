import RimProbeThinFrame

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {P Q L M : ℕ → Hue} {t i : ℕ} {a b c d e f g h r s : Hue}

lemma fourth_ink (k : FourNames a b c d) (r : Hue) :
    d = r ↔ ¬(a = r ∨ b = r ∨ c = r) := by
  constructor
  · rintro rfl m
    exact m.elim k.mv (fun n => n.elim k.nv k.uv)
  intro n
  rcases four_cover k r with y|y|y|y
  · exact (n (.inl y.symm)).elim
  · exact (n (.inr (.inl y.symm))).elim
  · exact (n (.inr (.inr y.symm))).elim
  · exact y.symm

lemma fourth_move (p : FourNames a b c d) (q : FourNames e f g h)
    (i : tonePair a e) (j : tonePair b f) (k : tonePair c g) : tonePair d h := by
  exact ⟨(fourth_ink p _).trans ((not_congr (or_congr i.1 (or_congr j.1 k.1))).trans
    (fourth_ink q _).symm),
    (fourth_ink p _).trans ((not_congr (or_congr i.2 (or_congr j.2 k.2))).trans
    (fourth_ink q _).symm)⟩

lemma fourth_swap (v : FourNames a b c d) : FourNames d b c a :=
  ⟨v.nv.symm,v.uv.symm,v.mv.symm,v.nu,v.mn.symm,v.mu.symm⟩

lemma fourth_unchanged (v : FourNames a b c d) (e : r ≠ a) (f : r ≠ c)
    (g : r ≠ d) : r = b := by
  rcases four_cover v r with l|l|l|l
  · exact (e l).elim
  · exact l
  · exact (f l).elim
  · exact (g l).elim

lemma verticalStep.apart (r : verticalStep a b) : a ≠ b := by
  rintro rfl
  exact r ⟨Iff.rfl,Iff.rfl⟩
end Frontier

end Xinghan.Plane
