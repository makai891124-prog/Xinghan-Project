import MixCritical

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {I : Type} {a b c d e : I} {R B : I → I → Prop}
variable {f : I → I → I → Pairing.Bit}


def Different (a b c d : I) := a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def FiveApart (a b c d e : I) :=
  Different a b c d ∧ a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e

def Leg (R : I → I → Prop) (f : I → I → I → Pairing.Bit) (a b c d : I) :=
  R a b ∧ R c d ∧ f a b c = f a b d

def SplitFour (R : I → I → Prop) (f : I → I → I → Pairing.Bit) (a b c d : I) :=
  Leg R f a b c d ∨ Leg R f a c b d ∨ Leg R f a d b c

structure Routes (R : I → I → Prop) (f : I → I → I → Pairing.Bit) : Prop where
  symm : ∀ {i j}, R i j → R j i
  split : ∀ a b c d, Different a b c d → SplitFour R f a b c d

def Incompatible (R B : I → I → Prop) := ∀ i j, R i j → B i j → False

def TriangleLaw (f : I → I → I → Pairing.Bit) :=
  ∀ a b c d, Different a b c d →
    f a b c = f a b d → f a c b = f a c d → f a d b = f a d c → False

lemma Incompatible.swap (z : Incompatible R B) : Incompatible B R :=
  fun i j p q => z i j q p

lemma Leg.flip (p : Leg R f a b c d) (r : Routes R f) : Leg R f a b d c :=
  ⟨p.1,r.symm p.2.1,p.2.2.symm⟩

lemma leg_forced (r : Routes R f) (s : Routes B f) (z : Incompatible R B)
    (t : TriangleLaw f) (k : Different a b c d) (j : R a b)
    (h : f a b c = f a b d) : R c d := by
  rcases s.split _ _ _ _ k with m|m|m
  · exact False.elim (z _ _ j m.1)
  · rcases r.split _ _ _ _ k with n|n|n
    · exact n.2.1
    · exact False.elim (z _ _ n.1 m.1)
    exact False.elim (t _ _ _ _ k h m.2.2 n.2.2)
  rcases r.split _ _ _ _ k with n|n|n
  · exact n.2.1
  · exact False.elim (t _ _ _ _ k h n.2.2 m.2.2)
  exact False.elim (z _ _ n.1 m.1)

end Marginal

end Xinghan.Plane
