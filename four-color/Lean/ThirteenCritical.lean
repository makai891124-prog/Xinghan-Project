import ThirteenGap

/-!
# 等号时，一个自由分量决定整组

若一侧已经住满，另一侧中每个实现都恰好有一个来自前者的前驱和一个后继。
若还在四分之一处取等，某个顶点的一种取色缺席就确定了一整半的选择。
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
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {j : K G v x l c} {u z w h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {S : List (V → Color)}

theorem Panel.sample.exhaust {β : Bool} {M : List (V → Color)} (h : P.sample u β M)
    (bad : ¬ DoubleUse G v) (ep : (cut G v).edge (x p) u) (eq : (cut G v).edge (x q) u)
    (full : Full (cut G v).edge (lanePin x l) c S)
    (cap : S.length ≤ 2*M.length) (ok : P.legal d₁) (bit : mask d₁ u = β) : d₁ ∈ M := by
  apply byContradiction
  intro no
  have e : P.sample u β (d₁ :: M) := by
    refine ⟨List.nodup_cons.mpr ⟨no,h.1⟩,?_⟩
    intro d m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨ok,bit⟩
    exact h.2 d m
  have := e.bound bad ep eq full
  rw [List.length_cons] at this
  omega

theorem Panel.cell_other (P : Panel G v x l f c)
    (bad : ¬ DoubleUse G v) (ep : (cut G v).edge (x p) u) (eq : (cut G v).edge (x q) u)
    (full : Full (cut G v).edge (lanePin x l) c S)
    (big : 2*P.space.length = S.length) (ok : P.legal d₁) (bit : mask d₁ u ≠ mask c u) :
    (∃ σ, P.half σ = d₁) ∧ P.send d₁ ∈ P.space := by
  have a := P.from_space P (fun _ _ => rfl) u
  have b := a.next bad ep eq
  have size : S.length ≤ 2*(P.space.map P.send).length := by simp only [List.length_map,big,Nat.le_refl]
  have into := b.exhaust bad ep eq full size ok (Bool.eq_not_of_ne bit)
  obtain ⟨z,m,e⟩ := List.mem_map.mp into
  obtain ⟨σ,rfl⟩ := P.space_code m
  have rev : mask (P.send d₁) u = mask c u :=
    (Bool.eq_not_of_ne (P.pq_flip bad ep eq ok)).trans (Bool.eq_not_of_ne (Ne.symm bit)).symm
  exact ⟨⟨σ,e⟩,a.exhaust bad ep eq full (Nat.le_of_eq big.symm) (P.send_legal bad ok) rev⟩

def Panel.one_bit (_ : Panel G v x l f c) (test : Bits G v x l c → Prop) :=
  ∃ (j : K G v x l c) (b : Bool), ∀ σ, test σ ↔ σ j = b

theorem Panel.read_bit (P : Panel G v x l f c) (test : Bits G v x l c → Prop)
    (σ : Bits G v x l c) (u : V)
    (hit : ∃ τ, test τ) (exactly : ∀ τ, test τ ↔ P.start τ u ≠ P.start σ u) :
    P.one_bit test := by
  cases k : tag (cut G v).edge (lanePin x l) c u with
  | none =>
    obtain ⟨τ,h⟩ := hit
    exact ((exactly τ).mp h (by simp [start,realize,k,BitFiber.read])).elim
  | some j =>
    refine ⟨j,!(σ j),fun τ => ?_⟩
    rw [exactly]
    simp only [start,realize,k,BitFiber.read,change,ne_eq,Prod.mk.injEq,true_and]
    simp
    exact ⟨Bool.eq_not_of_ne,fun e => by rw [e]; simp⟩

def Panel.leads (P : Panel G v x l f c) (_ : Panel G v x l f c') (σ : Bits G v x l c) :=
  mask (P.half σ) = mask c'

def Panel.comes (P : Panel G v x l f c) (Q : Panel G v x l f c') (σ : Bits G v x l c) :=
  ∃ η, Q.half η = P.start σ

def Panel.door (P : Panel G v x l f c) (Q : Panel G v x l f c') :=
  P.one_bit (P.leads Q) ∨ P.one_bit (P.comes Q)

/-! 投影对在四分之三处取等时的精确方向。 -/

theorem Panel.critical_door (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (same : Same (lanePin x l) c c')
    (full : Full (cut G v).edge (lanePin x l) c S)
    (ep : (cut G v).edge (x p) u) (eq : (cut G v).edge (x q) u)
    (opp : mask c u ≠ mask c' u)
    (big : 2*P.space.length = S.length) (small : 4*Q.space.length = S.length)
    (hole : P.gap Q w ∨ Q.gap P w) : P.door Q := by
  have a := P.from_space P (fun _ _ => rfl) u
  have b := P.from_space Q same u
  have toB := a.next bad ep eq
  have toA := b.next bad ep eq
  rw [← Bool.eq_not_of_ne opp.symm] at toB
  rw [← Bool.eq_not_of_ne opp] at toA
  have q0 := Q.space_pos
  let η : Bits G v x l c' := fun _ => false
  have via := P.cell_other bad ep eq full big (b.2 _ (Q.start_mem η)).1
    (show mask (Q.start η) u ≠ mask c u from Ne.symm opp)
  rcases hole with (⟨σ,k⟩|⟨τ,k⟩)|(⟨τ,k⟩|⟨σ,k⟩)
  · left
    obtain ⟨M,nd,sub,size,col⟩ := P.large_slice σ w
    have z := (a.part nd sub).next bad ep eq
    rw [← Bool.eq_not_of_ne opp.symm] at z
    have apart : ∀ d ∈ M.map P.send, d ∈ Q.space → False := by
      intro d m n
      obtain ⟨e,t,rfl⟩ := List.mem_map.mp m
      obtain ⟨j,rfl⟩ := P.space_code (sub t)
      exact k j (col _ t) (Q.space_spec.mp n).2
    obtain ⟨ξ,hh⟩ := via.1
    refine P.read_bit (P.leads Q) σ w ⟨ξ,?h⟩ ?_
    case h => exact (Q.space_spec.mp (hh.symm ▸ Q.start_mem η)).2
    intro τ
    refine ⟨fun t c => k τ c t,fun ne => ?_⟩
    have cap : S.length ≤ 2*(M.map P.send ++ Q.space).length := by
      rw [List.length_append,List.length_map]
      omega
    have hit := (z.join b apart).exhaust bad ep eq full cap
      (toB.2 _ (List.mem_map.mpr ⟨_,P.start_mem τ,rfl⟩)).1
      (toB.2 _ (List.mem_map.mpr ⟨_,P.start_mem τ,rfl⟩)).2
    rcases List.mem_append.mp hit with m|m
    · obtain ⟨d,t,e⟩ := List.mem_map.mp m
      have id := P.send_inj bad (a.2 _ (sub t)).1 (a.2 _ (P.start_mem τ)).1 e
      exact (ne (id ▸ col _ t)).elim
    exact (Q.space_spec.mp m).2
  · obtain ⟨M,nd,sub,size,col⟩ := Q.large_slice τ w
    have apart : ∀ d ∈ P.space.map P.send, d ∈ M → False := by
      intro d m n
      obtain ⟨e,t,rfl⟩ := List.mem_map.mp m
      obtain ⟨ξ,rfl⟩ := P.space_code t
      exact k ξ (Q.space_spec.mp (sub n)).2 (col _ n)
    have r := (toB.join (b.part nd sub) apart).bound bad ep eq full
    rw [List.length_append,List.length_map] at r
    omega
  · have m := Q.start_mem τ
    have n := P.cell_other bad ep eq full big (b.2 _ m).1 (show
      mask (Q.start τ) u ≠ mask c u from Ne.symm opp)
    exact (k τ rfl (P.space_spec.mp n.2).2).elim
  right
  obtain ⟨M,nd,sub,size,col⟩ := P.large_slice σ w
  have apart : ∀ d ∈ Q.space.map P.send, d ∈ M → False := by
    intro d m n
    obtain ⟨e,t,rfl⟩ := List.mem_map.mp m
    obtain ⟨j,rfl⟩ := Q.space_code t
    exact k j (P.space_spec.mp (sub n)).2 (col _ n)
  obtain ⟨ξ,hh⟩ := P.space_code via.2
  refine P.read_bit (P.comes Q) σ w ⟨ξ,η,hh⟩ ?_
  intro τ
  constructor
  · rintro ⟨j,hj⟩ e
    have t : Q.half j ∈ P.space := hj.symm ▸ P.start_mem τ
    exact k j (P.space_spec.mp t).2 ((congrFun hj w).trans e)
  intro ne
  have cap : S.length ≤ 2*(Q.space.map P.send ++ M).length := by
    rw [List.length_append,List.length_map]
    omega
  have hit := (toA.join (a.part nd sub) apart).exhaust bad ep eq full cap
    (a.2 _ (P.start_mem τ)).1 (a.2 _ (P.start_mem τ)).2
  obtain ⟨d,t,e⟩ := List.mem_map.mp ((List.mem_append.mp hit).resolve_right
    (fun m => ne (col _ m)))
  obtain ⟨j,rfl⟩ := Q.space_code t
  exact ⟨j,e⟩

theorem Panel.quarter_door (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (same : Same (lanePin x l) c c')
    (diff : mask c ≠ mask c') (full : Full (cut G v).edge (lanePin x l) c S)
    (rim : RimLaw (cut G v).edge x)
    (big : 2*P.space.length = S.length) (small : 4*Q.space.length = S.length) :
    P.door Q := by
  obtain ⟨u,ep,eq⟩ := rim.pq P.wheel
  have opp : mask c u ≠ mask c' u := by
    intro sameBit
    have a := P.from_space P (fun _ _ => rfl) u
    have b := P.from_space Q same u
    rw [← sameBit] at b
    have more := (a.join b (fun d m n => diff
      ((P.space_spec.mp m).2.symm.trans (Q.space_spec.mp n).2))).bound bad ep eq full
    rw [List.length_append] at more
    have := Q.space_pos
    omega
  obtain ⟨w,h⟩ := P.pair_gap Q same rim bad
  exact P.critical_door Q bad same full ep eq opp big small h

theorem Panel.quarter_either (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (same : Same (lanePin x l) c c') (diff : mask c ≠ mask c')
    (full : Full (cut G v).edge (lanePin x l) c S) (rim : RimLaw (cut G v).edge x)
    (bad : ¬ DoubleUse G v) (tight : 4*(P.space.length+Q.space.length) = 3*S.length) :
    (2*P.space.length = S.length ∧ 4*Q.space.length = S.length ∧ P.door Q) ∨
    (2*Q.space.length = S.length ∧ 4*P.space.length = S.length ∧ Q.door P) := by
  rcases (P.quarter_out Q same diff full rim bad).2.1 tight with ⟨m,n⟩|⟨m,n⟩
  · exact .inl ⟨m,n,P.quarter_door Q bad same diff full rim m n⟩
  exact .inr ⟨m,n,Q.quarter_door P bad (fun _ k => (same _ k).symm)
    (Ne.symm diff) (P.full_rebase Q same full) rim m n⟩

end Xinghan.Joint
