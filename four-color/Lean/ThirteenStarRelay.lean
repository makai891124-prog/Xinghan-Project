import ThirteenStarAlternate

/-! 另一端已经走完六次时，例外点两侧的起伏实际相等，因而可以统一标定。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


variable (t : StarRun P Q R j p₀ q₀)

theorem StarRun.other_end (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (k : t.site fs u) (r : t.flip.site fs z)
    (m : CyclicFace fs u a b) :
    ((P.frame a).ad ∨ a = z) ∧ ((P.frame b).ad ∨ b = z) := by
  obtain ⟨ab,_,da⟩ := edges_of_cyclic surf m
  constructor
  · rcases P.adjacent_row t.out k.1.1 ab with on|⟨ad,_⟩
    · exact .inr (t.flip.unique_blue surf len (t.blue_step k.1 on ab)
        ⟨_,_,cyclic_next m⟩ r.1 r.2.1)
    exact .inl ad
  rcases P.adjacent_row t.out k.1.1 ((cut G v).symm da) with on|⟨ad,_⟩
  · exact .inr (t.flip.unique_blue surf len (t.blue_step k.1 on ((cut G v).symm da))
      ⟨_,_,cyclic_next (cyclic_next m)⟩ r.1 r.2.1)
  exact .inl ad

theorem StarRun.see_cyan (k : t.flip.blue z) : (t.front z).now.lc := by
  have e := P.interchange t.out t.ne t.h t.k t.h' (.inl k.1)
  exact Frame.ex_blue (Frame.exchanged_flip e) k.2

theorem StarRun.fan_step (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (k : t.site fs u) (r : t.flip.site fs z)
    (free : (t.front z).mid.insideBC)
    (n : a ≠ u) (p : b ≠ u) (m : CyclicFace fs z a b) :
    (t.front a).mid.rootA ↔ ¬(t.front b).mid.rootA := by
  obtain ⟨s,l⟩ := t.flip.other_end surf len r k m
  have w := t.aligned surf len (cyclic_next m) (.inr (.inr r.1.1))
  exact ViewPair.root_near w.2.1 (ViewPair.aligned_outer w (t.outer_now (s.resolve_right n)))
    (t.outer_now (l.resolve_right p)) (t.see_cyan r.1) free

theorem StarRun.relay (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (comp : t.flip.complete_arm fs z u)
    (free : (t.front z).mid.insideBC) (left : CyclicFace fs u z w) (right : CyclicFace fs u g z) :
    (t.front w).rise (t.front z) = (t.front g).rise (t.front z) := by
  obtain ⟨r,k,a,b,d,e,h,i,⟨s₁,s₂,s₃,s₄,s₅,s₆,_⟩,entries,first,last⟩ := comp
  have wa := last _ (cyclic_next left)
  have ga := first _ (cyclic_next (cyclic_next right))
  have start := t.gap_a surf len k.1 r.1.1 free left
  have stop := t.gap_d surf len k.1 r.1.1 free right
  apply ViewPair.same_free_rise start stop (t.see_cyan r.1) free
  rw [wa,ga]
  have nz (y : V) (h : (y,z) ∈ [(a,z),(b,z),(d,z),(e,z),(h,z),(i,z)]) : y ≠ u := by
    intro eq
    have p := entries.2.mem_iff.mpr h
    have ad : P.into z (y,z) := of_decide_eq_true (List.mem_filter.mp p).2
    subst y
    exact t.no_outer k.1 ad.2
  have s := t.fan_step surf len k r free (nz a (by simp)) (nz b (by simp)) s₂
  have v₁ := t.fan_step surf len k r free (nz b (by simp)) (nz d (by simp)) s₃
  have v₂ := t.fan_step surf len k r free (nz d (by simp)) (nz e (by simp)) s₄
  have v₃ := t.fan_step surf len k r free (nz e (by simp)) (nz h (by simp)) s₅
  have v₄ := t.fan_step surf len k r free (nz h (by simp)) (nz i (by simp)) s₆
  grind only

end Xinghan.Joint
