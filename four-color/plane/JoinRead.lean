import JoinPhase

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}


def paint (keep shade : Bool) : Color :=
  if keep then Color1 else if shade then Color2 else Color3

def edgeColors (M z : D → Bool) (x : D) := paint (M x) (z x)

lemma paint_cross : ∀ m b u : Bool, (b = true → m = true) →
    paint m ((u ^^ (!m)) ^^ (!b)) = paint m u := by decide

lemma paint_rule {m n k : Bool} (h : oneOf m n k) (u : Bool) :
    addc (paint k ((u ^^ (!n)) ^^ (!k))) (paint n (u ^^ (!n))) = paint m u := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> cases u <;> rfl

theorem Cover.tait [Fintype D] (c : Cover G M H) (t : Sheet G M H z) :
    Tait G (edgeColors M z) := by
  constructor
  · intro x
    rw [edgeColors,edgeColors,c.matchG.both,t.across]
    exact paint_cross _ _ _ (c.sub x)
  · intro x
    rw [edgeColors]
    cases M x <;> cases z x <;> decide
  intro x
  simp only [edgeColors,t.turn]
  exact paint_rule (c.matchG.one x) _

def selected (a : D → Color) (x : D) : Bool := decide (a x = Color1)

def flag (a b : Color) : Bool := if a = Color1 then decide (b = Color3)
  else decide (a = Color2)

def phase (G : Hypermap D) (a : D → Color) (x : D) := flag (a x) (a (G.node x))

def sameBit (G : Hypermap D) (a : D → Color) (x : D) :=
  selected a x && (phase G a x == phase G a (G.edge x))

lemma read_paint : ∀ a b : Color, a ≠ Color0 → paint (decide (a = Color1)) (flag a b) = a :=
  by decide

lemma read_rule : ∀ a b c : Color, a ≠ Color0 → b ≠ Color0 → c ≠ Color0 →
    addc c b = a →
    oneOf (decide (a = Color1)) (decide (b = Color1)) (decide (c = Color1)) ∧
    flag b c = (flag a b ^^ (!decide (b = Color1))) := by
  unfold oneOf
  decide

lemma read_cross : ∀ a b c : Color,
    flag a c = ((flag a b ^^ (!decide (a = Color1))) ^^
      (!(decide (a = Color1) && (flag a b == flag a c)))) := by decide

end Pairing

end Xinghan.Plane
