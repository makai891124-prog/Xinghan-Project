import MixJoining

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U W Z : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {a b c d e : I} {p : I → D}

open Pairing


open Fin.CommRing
variable {f g l r : D → Bit}


def EvenAt (G : Hypermap D) (f : D → Bit) :=
  ∀ x, f x + f (G.node x) + f (G.node (G.node x)) = 0

def constantFace (G : Hypermap D) (f : D → Bit) := ∀ x, f (G.face x) = f x

def signal (G : Hypermap D) (f : D → Bit) (x : D) := f x + f (G.edge x)

def shift (G : Hypermap D) (g : D → Bit) : Moves G Bit where
  e x t := t + g x
  n x t := t - g (G.node x)
  f _ t := t
  triangle x t := by rw [G.edgeK,add_sub_cancel_right]

theorem integrate_bits (h : G.PlainCubic) (hp : G.Planar)
    (e : ∀ x, g (G.edge x) = g x) (a : EvenAt G g) :
    ∃ f, constantFace G f ∧ ∀ x, signal G f x = g x := by
  have m : (shift G g).Flat := by
    constructor
    · refine return_two (fun x => G.plainP.mp h.plain x (Set.mem_univ x)) ?_
      intro x t
      change t + g x + g (G.edge x) = t
      rw [e,add_assoc,double,add_zero]
    · refine return_three (fun x => G.cubicP.mp h.cubic x (Set.mem_univ x)) ?_
      intro x t
      change t - g (G.node x) - g (G.node (G.node x)) -
        g (G.node (G.node (G.node x))) = t
      rw [sub_sub,sub_sub,←add_assoc,a,sub_zero]
    exact stay _
  obtain ⟨f,k⟩ := (shift G g).integrate hp m
  refine ⟨f,k.face,?_⟩
  intro x
  have i : f (G.edge x) = f x + g x := k.edge x
  rw [signal,i,←add_assoc,double,zero_add]

def bval (u : D → ℚ) (x : D) : Bit := if u x = 1 then 1 else 0

def delta (u v : D → ℚ) (x : D) := bval u x + bval v x

lemma turn_sum (q : Integral (net h) u) (x : D) :
    bval u x + bval u (G.node x) + bval u (G.node (G.node x)) = 1 := by
  have k := q.vertex (site G x)
  rw [local_mass] at k
  rcases q.binary x with a|a <;> rcases q.binary (G.node x) with b|b <;>
    rcases q.binary (G.node (G.node x)) with c|c <;>
    norm_num [a,b,c] at k <;> simp [bval,a,b,c]

lemma delta_turn (m : Integral (net h) u) (n : Integral (net h) v) :
    EvenAt G (delta u v) := by
  intro x
  unfold delta
  rw [add_add_add_comm (bval u x) (bval v x),add_add_add_comm,turn_sum m,turn_sum n,double]

end Marginal

end Xinghan.Plane
