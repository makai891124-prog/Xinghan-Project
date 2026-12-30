import JoinEncode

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


def EvenBlocks (G : Hypermap D) (M : D → Bool) : Prop :=
  ∀ y, Fintype.card {x // connect (adj G M) y x} % 2 = 0

omit [Fintype D] in
lemma as_home (x y : D) : connect (adj G M) y x ↔ home G M y = home G M x := by
  refine ⟨home_eq,fun e => ?_⟩
  have i := to_home G M y
  rw [e] at i
  exact connect_trans ((adj_sym G M) _ _ i) (to_home G M x)

lemma card_at (M : D → Bool) (y : D) :
    (pile G M (fun _ => 1) (home G M y)).val =
    Fintype.card {x // connect (adj G M) y x} % 2 := by
  simp only [pile,here,one_mul,Finset.sum_boole,Fin.val_natCast]
  rw [Fintype.card_subtype]
  congr 2
  ext x
  simp only [Finset.mem_filter,as_home]

theorem blocks_iff (h : G.Plain) :
    EvenBlocks G M ↔ Sent G M (fun _ => 1) := by
  constructor
  · intro p
    have k (y : D) : pile G M (fun _ => 1) y = 0 := by
      by_cases e : ∃ x, y = home G M x
      · obtain ⟨x,rfl⟩ := e
        exact Fin.ext ((card_at (G := G) M x).trans (p x))
      have n : ∀ x, y ≠ home G M x := not_exists.mp e
      simp [pile,here,n]
    simpa only [k,add_zero] using concentrate h M (fun _ => 1)
  intro t y
  have r : pile G M (fun _ => 1) (home G M y) = 0 :=
    t.vanish h (home_probe G M (home G M y))
  rw [←card_at M y,r]
  rfl

theorem match_iff (h : G.Plain) (hp : G.Planar) (p : Perfect G M) :
    EvenBlocks G M ↔ ∃ H, Cover G M H := by
  rw [blocks_iff h,sent_iff h,fixed_iff h hp p]

end Pairing

end Xinghan.Plane
