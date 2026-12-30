import MixCrossing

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


lemma TracePair.rev (h : G.Plain) (m : TracePair G p f a b) :
    TracePair G (G.edge ∘ p) f a b :=
  ⟨m.face,fun i => (signal_reverse h f (p i)).trans (m.ports i)⟩

omit [Fintype D] in
lemma TracePair.equal (m : TracePair G p f a b) (t : c ≠ a) (u : c ≠ b) :
    f (G.edge (p c)) = f (p c) := by
  apply Eq.symm
  apply (bit_zero _ _).mp
  change signal G f (p c) = 0
  simp [m.ports,pairBit,here,t,u]

variable [Fintype I] {F : I → I → D → Bit}

lemma shared (h : G.Plain) (q : Bank G U p)
    (m : TracePair G p f a b) (n : TracePair G p g a c) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) :
    f (p a) + f (p c) = 1 + (g (p a) + g (p b)) := by
  have k : g (G.edge (p a)) = 1 + g (p a) := by
    have v := n.ports a
    simp [signal,pairBit,here,ac] at v
    rw [←v,add_assoc,add_comm (g (G.edge (p a))),←add_assoc,double,zero_add]
  rw [crossing h q m n,k,n.equal ab.symm bc,add_assoc]

theorem trace_triangle (h : G.Plain) (q : Bank G U p)
    (g : ∀ a b, TracePair G p (F a b) a b) :
    TriangleLaw (fun a b i => F a b (p i)) := by
  intro a b c d y l t r
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := y
  have i := shared h q (g a b) (g a c) ab ac bc
  have j := shared h q (g a b) (g a d) ab ad bd
  have k := shared h q (g a c) (g a d) ac ad cd
  dsimp only at l t r
  rw [l,t] at i
  rw [r] at j
  have e := add_left_cancel (i.symm.trans j)
  rw [e] at k
  exact zero_ne_one (add_right_cancel ((zero_add _).trans k))

end Marginal

end Xinghan.Plane
