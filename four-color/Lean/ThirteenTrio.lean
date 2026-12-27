import ThirteenCritical

/-!
# 恰有三组时，一大两小且两小等重

只要求反向边相消和逐面闭合所给的边界规律。权重关系来自换色的
单射和逐点不可满射，不必再使用组大小是二的幂这一先验。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin)
open Xinghan.Twin (K)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {j : K G v x l c} {u z g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {c'' : V → Color}
variable {R : Panel G v x l f c''}

structure Trio (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') : Prop where
  ab : Same (lanePin x l) c c'
  ac : Same (lanePin x l) c c''
  left : mask c ≠ mask c'
  right : mask c ≠ mask c''
  apart : mask c' ≠ mask c''
  covers : ∀ d, P.legal d → mask d = mask c ∨ mask d = mask c' ∨ mask d = mask c''

theorem Trio.rot (h : Trio P Q R) : Trio Q R P where
  ab := fun _ m => (h.ac _ m).trans (h.ab _ m).symm
  ac := fun _ m => (h.ab _ m).symm
  left := h.apart
  right := Ne.symm h.left
  apart := Ne.symm h.right
  covers d t := by
    have := h.covers d ⟨t.1,fun _ m => (t.2 _ m).trans (h.ab _ m)⟩
    grind only

theorem Trio.full (h : Trio P Q R) :
    Full (cut G v).edge (lanePin x l) c (P.space ++ Q.space ++ R.space) := by
  intro d
  simp only [List.mem_append]
  constructor
  · rintro ((m|m)|m)
    · exact (P.space_spec.mp m).1
    · exact (P.close_space Q h.ab m).1
    · exact (P.close_space R h.ac m).1
  intro ok
  rcases h.covers d ok with k|k|k
  · exact .inl (.inl (P.space_spec.mpr ⟨ok,k⟩))
  · exact .inl (.inr (Q.space_spec.mpr
      ⟨⟨ok.1,fun _ m => (ok.2 _ m).trans (h.ab _ m).symm⟩,k⟩))
  · exact .inr (R.space_spec.mpr
      ⟨⟨ok.1,fun _ m => (ok.2 _ m).trans (h.ac _ m).symm⟩,k⟩)

theorem Trio.weights (h : Trio P Q R) (bad : ¬ DoubleUse G v)
    (rim : RimLaw (cut G v).edge x)
    (ep : (cut G v).edge (x p) u) (eq : (cut G v).edge (x q) u)
    (matchBit : mask c' u = mask c'' u) :
    mask c u ≠ mask c' u ∧ P.space.length = 2*Q.space.length ∧
      Q.space.length = R.space.length := by
  have b := P.from_space Q h.ab u
  have r := P.from_space R h.ac u
  rw [← matchBit] at r
  have both := b.join r fun _ m n =>
    h.apart ((Q.space_spec.mp m).2.symm.trans (R.space_spec.mp n).2)
  have close := both.bound bad ep eq h.full
  have m := P.pair_mass Q h.ab h.left h.full rim bad
  have n := P.pair_mass R h.ac h.right h.full rim bad
  simp only [List.length_append] at close m n
  have one := Q.space_pos
  have two := R.space_pos
  refine ⟨?_,by omega⟩
  intro e
  have a := P.from_space P (fun _ _ => rfl) u
  rw [e] at a
  have more := (a.join b fun _ m n =>
    h.left ((P.space_spec.mp m).2.symm.trans (Q.space_spec.mp n).2)).bound bad ep eq h.full
  simp only [List.length_append] at more
  omega

/-! 两条分支共用一个自由位。方向允许是去向或来向，结论不要求两者相同。 -/

theorem Trio.branches (h : Trio P Q R) (bad : ¬ DoubleUse G v)
    (ep : (cut G v).edge (x p) u) (eq : (cut G v).edge (x q) u)
    (matchBit : mask c' u = mask c'' u) (opp : mask c u ≠ mask c' u)
    (weight : P.space.length = 2*Q.space.length) (equal : Q.space.length = R.space.length)
    (σ : Bits G v x l c) :
    (P.leads R σ ↔ ¬P.leads Q σ) ∧ (P.comes R σ ↔ ¬P.comes Q σ) := by
  have a := P.from_space P (fun _ _ => rfl) u
  have b := P.from_space Q h.ab u
  have d := P.from_space R h.ac u
  rw [← matchBit] at d
  have start := (a.2 _ (P.start_mem σ)).1
  have diff : mask (P.half σ) ≠ mask c := fun k =>
    P.pq_flip bad ep eq start (congrFun k u)
  have both := b.join d fun _ m n =>
    h.apart ((Q.space_spec.mp m).2.symm.trans (R.space_spec.mp n).2)
  have next := both.next bad ep eq
  rw [← Bool.eq_not_of_ne opp] at next
  constructor
  · have t := (h.covers _ (P.send_legal bad start)).resolve_left diff
    exact ⟨fun r q => h.apart ((show mask (P.half σ) = _ from q).symm.trans r),
      fun q => t.resolve_left q⟩
  constructor
  · rintro ⟨τ,r⟩ ⟨η,q⟩
    have g := P.send_inj bad (b.2 _ (Q.start_mem η)).1 (d.2 _ (R.start_mem τ)).1
      (q.trans r.symm)
    exact h.apart (((Q.space_spec.mp (Q.start_mem η)).2.symm.trans
      (congrArg mask g)).trans (R.space_spec.mp (R.start_mem τ)).2)
  intro no
  have cap : (P.space ++ Q.space ++ R.space).length ≤
      2*((Q.space ++ R.space).map P.send).length := by
    simp only [List.length_map,List.length_append]
    omega
  have yes := next.exhaust bad ep eq h.full cap start (a.2 _ (P.start_mem σ)).2
  obtain ⟨z,m,e⟩ := List.mem_map.mp yes
  rcases List.mem_append.mp m with m|m
  · obtain ⟨τ,rfl⟩ := Q.space_code m
    exact (no ⟨τ,e⟩).elim
  obtain ⟨τ,rfl⟩ := R.space_code m
  exact ⟨τ,e⟩

def Panel.forked (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') :=
  P.space.length = 2*Q.space.length ∧ Q.space.length = R.space.length ∧
  (∀ σ, (P.leads R σ ↔ ¬P.leads Q σ) ∧ (P.comes R σ ↔ ¬P.comes Q σ)) ∧
  ∃ (j : K G v x l c) (b : Bool),
    (∀ σ, (P.leads Q σ ↔ σ j = b) ∧ (P.leads R σ ↔ σ j ≠ b)) ∨
    (∀ σ, (P.comes Q σ ↔ σ j = b) ∧ (P.comes R σ ↔ σ j ≠ b))

theorem Trio.forked (h : Trio P Q R) (bad : ¬ DoubleUse G v)
    (rim : RimLaw (cut G v).edge x)
    (ep : (cut G v).edge (x p) u) (eq : (cut G v).edge (x q) u)
    (matchBit : mask c' u = mask c'' u) : P.forked Q R := by
  obtain ⟨opp,m,n⟩ := h.weights bad rim ep eq matchBit
  have t := h.branches bad ep eq matchBit opp m n
  have big : 2*P.space.length = (P.space ++ Q.space ++ R.space).length := by
    simp only [List.length_append]; omega
  have small : 4*Q.space.length = (P.space ++ Q.space ++ R.space).length := by omega
  refine ⟨m,n,t,?_⟩
  rcases P.quarter_door Q bad h.ab h.left h.full rim big small with ⟨j,b,k⟩|⟨j,b,k⟩
  · exact ⟨j,b,.inl fun σ => ⟨k σ,(t σ).1.trans (not_congr (k σ))⟩⟩
  exact ⟨j,b,.inr fun σ => ⟨k σ,(t σ).2.trans (not_congr (k σ))⟩⟩

theorem Trio.one_direction (h : Trio P Q R) (bad : ¬ DoubleUse G v)
    (rim : RimLaw (cut G v).edge x) :
    P.forked Q R ∨ Q.forked R P ∨ R.forked P Q := by
  obtain ⟨u,ep,eq⟩ := rim.pq P.wheel
  by_cases k : mask c' u = mask c'' u
  · exact .inl (h.forked bad rim ep eq k)
  by_cases g : mask c'' u = mask c u
  · exact .inr (.inl (h.rot.forked bad rim ep eq g))
  exact .inr (.inr (h.rot.rot.forked bad rim ep eq
    ((Bool.eq_not_of_ne (Ne.symm g)).trans (Bool.eq_not_of_ne k).symm)))

end Xinghan.Joint
