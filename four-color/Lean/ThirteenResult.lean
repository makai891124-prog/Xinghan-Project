import ThirteenEighteen
import ThirteenFillRules

/-!
# 任意长度的必要条件

先选同一个切片，再在该切片里挑一个分量。对这个分量的所有相反非零起点，
都得到外项的定量下界。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}

def Setup.fullCost (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ τ : Bits G v x l c) (i : K G v x l c) :=
  6 * (P.outerSum fs σ i).natAbs + 6 * (P.outerSum fs τ i).natAbs + 6 ≤
    (fs.flatMap (P.collarAt i)).length

theorem Setup.under_cost (P : Setup G v x l f c)
    (bad : ¬ DoubleUse G v) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (fill : TriangleSpan (cut G v).edge)
    {M : List (K G v x l c)} (sub : M ⊆ P.bc)
    (same : Frozen M ρ σ) (same' : Frozen M ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) (nz' : P.net fs τ i ≠ 0)
    (short : ¬ P.fullCost fs σ τ i) : P.separates fs ρ M i := by
  have go : P.out σ i ≠ σ i := fun e => nz (P.net_zero fs e)
  have go' : P.out τ i ≠ τ i := fun e => nz' (P.net_zero fs e)
  have := P.only_outer bad surface go
  have := P.only_outer bad surface go'
  obtain ⟨doors,b,ext,back,front⟩ := P.budget_ports (P.all_live_of_bad bad) surface links
    go go' (same.subset sub) (same'.subset sub) diff fill (by omega) (by omega) (Nat.lt_of_not_le short)
  exact ⟨σ,τ,b,same,same',doors,ext,back,front⟩

theorem Setup.cost_somewhere (P : Setup G v x l f c)
    (bad : ¬ DoubleUse G v) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (fill : TriangleSpan (cut G v).edge)
    {M : List (K G v x l c)} (sub : M ⊆ P.bc) (ne : M ≠ []) (ρ : Bits G v x l c) :
    ∃ i ∈ M, ∀ σ τ, Frozen M ρ σ → Frozen M ρ τ → σ i ≠ τ i →
      P.net fs σ i ≠ 0 → P.net fs τ i ≠ 0 → P.fullCost fs σ τ i := by
  apply byContradiction
  intro no
  apply ne
  apply P.no_separating_family (ρ := ρ) (P.all_live_of_bad bad) surface links sub
  intro i mi
  by_cases h : P.separates fs ρ M i
  · exact h
  exact (no ⟨i,mi,fun σ τ a b diff q g => byContradiction fun n =>
    h (P.under_cost bad surface links fill sub a b diff q g n)⟩).elim

def Setup.outerWitness (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :=
  P.oddRecord fs σ i ∧ P.innerSum fs σ i true = 0 ∧
  P.net fs σ i = 10 * P.outerSum fs σ i ∧ ¬ 2 ∣ P.outerSum fs σ i ∧
  P.dividesRoads σ i ∧ ∃ a z, P.overlap fs σ i a z

theorem Setup.outer_witness (P : Setup G v x l f c)
    (bad : ¬ DoubleUse G v) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (h : P.oddRecord fs σ i) :
    P.outerWitness fs σ i := by
  have all := P.all_live_of_bad bad
  have go := h.2.1
  have zero := P.inner_forced_zero bad surface go
  obtain ⟨odd,_,roads,_⟩ := h.2.2.2.2.resolve_right (fun d => d.2.1 (by omega))
  exact ⟨h,zero,P.only_outer bad surface go,odd,roads,
    P.true_overlap (all σ) (all _) surface links (by omega)⟩

theorem Setup.paired_eighteen (P : Setup G v x l f c)
    (bad : ¬ DoubleUse G v) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (fill : TriangleSpan (cut G v).edge)
    (ρ : Bits G v x l c) :
    ∃ M α i, M ⊆ P.bc ∧ Frozen P.bc ρ α ∧ i ∈ M ∧
      (∀ σ, Frozen M α σ → ∀ j, P.oddRecord fs σ j → j ∈ M) ∧
      (∀ j ∈ M, ∀ b, ∃ σ, Frozen M α σ ∧ σ j = b ∧ P.outerWitness fs σ j) ∧
      18 ≤ (fs.flatMap (P.collarAt i)).length ∧
      ∀ σ τ, Frozen M α σ → Frozen M α τ → σ i ≠ τ i →
        P.net fs σ i ≠ 0 → P.net fs τ i ≠ 0 → P.fullCost fs σ τ i := by
  obtain ⟨M,α,sub,fr,ne,_,stay,each⟩ := P.odd_slice bad surface links ρ
  obtain ⟨i,m,cap⟩ := P.cost_somewhere bad surface links fill sub ne α
  refine ⟨M,α,i,sub,fr,m,stay,?_,?_,cap⟩
  · intro j mj b
    obtain ⟨σ,t,h,r⟩ := (each j mj).2 b
    exact ⟨σ,t,h,P.outer_witness bad surface links r⟩
  obtain ⟨σ,s,x,h⟩ := (each i m).2 false
  obtain ⟨τ,t,y,k⟩ := (each i m).2 true
  have eq := P.only_outer bad surface h.2.1
  have eq' := P.only_outer bad surface k.2.1
  obtain ⟨_,w⟩ := h.2.2.1
  obtain ⟨_,w'⟩ := k.2.2.1
  have bound := cap σ τ s t (by simp [x,y]) (by omega) (by omega)
  unfold Setup.fullCost at bound
  omega

/-! 正面回答四个剩余位置的问题。严格的是带扇区标记的界。 -/

theorem Setup.specific_defect (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (fill : TriangleSpan (cut G v).edge) (nz : P.innerSum fs σ i true ≠ 0) :
    ∃ a b, (a,b) ∈ fs.flatMap (P.collarAt i) ∧ ¬ P.sharedAD σ τ a ∧
      P.port σ a ∧ P.collar i a b ∧
      ∀ y, P.owner y = some i → (cut G v).edge y a → (cut G v).edge b y →
      (2 * (P.oppPass σ a b y + P.oppPass τ a b y -
        (P.sharedPot σ τ a - P.sharedPot σ τ b)) - (P.mark σ τ b y - P.mark σ τ a y)).natAbs < 2 := by
  rcases P.port_or_hole all surface links go nz with ⟨a,d,g,k⟩|⟨u,j,ad,tj,fail⟩
  · obtain ⟨b,m⟩ := P.flag_site _ (all σ) surface g k
    have off : ¬ P.sharedAD σ τ a := fun z => k.1 (z.1.mpr k.2.2)
    have ab := P.mem_collar surface m
    refine ⟨a,b,m,off,k,ab,?_⟩
    intro y my ya by'
    have t := P.mark_any (all σ) (all τ) surface go go' same same' diff nz ab my ya by'
    have r := unit_nonneg (P.port σ b)
    simp only [Setup.portCost,show unitOf (P.port σ a) = 1 from ite_eq_left k,
      show unitOf (¬ P.sharedAD σ τ a) = 1 from ite_eq_left off] at t
    omega
  exact (fail (P.throat_exact fill ad tj i)).elim

theorem Setup.four_remaining (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (four : P.rest fs σ τ i = 4)
    (small_or_fill : (fs.flatMap (P.collarAt i)).length = 12 ∨ TriangleSpan (cut G v).edge) :
    P.innerSum fs σ i true = 0 ∧ P.innerSum fs τ i true = 0 := by
  have eq := P.inner_rigid (all σ) (all τ) surface go go' same same'
  rw [← eq,and_self]
  rcases small_or_fill with sm|fill
  · have := P.fan_total all surface go go' same same' diff
    unfold Setup.rest at four
    omega
  apply byContradiction
  intro n
  have := P.rest_strict all surface links fill go go' same same' diff n
  omega

theorem Setup.twelve_excluded (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (twelve : (fs.flatMap (P.collarAt i)).length = 12) :
    P.net fs σ i = 0 ∨ P.net fs τ i = 0 := by
  apply or_iff_not_imp_left.mpr
  intro h
  apply byContradiction
  intro k
  have := P.pair_sixteen all surface links same same' diff h k
  omega

/-!
# 第十三次推演的出口与两张读数上同时存在的长表

十二项与十四项不需要闭路填充。以下把有填充时的十六项结论和
跨长度的邻边条件合在一起，并把失败证书分别放回两张第一位读数。
-/

def Setup.hasGuard (P : Setup G v x l f c) (i : K G v x l c) :=
  ∃ (σ : Bits G v x l c), ∃ y z, P.owner y = some i ∧ P.owner z = some i ∧
    (cut G v).edge y z ∧ runHit G v x f (P.start σ) 4 y ∧
      P.half σ y = f A ∧ mask (P.half σ) z = (f B).1

theorem Setup.guarded_zero (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (fs : List (Ten.Face V)) (guard : P.hasGuard i)
    (σ : Bits G v x l c) : P.net fs σ i = 0 := by
  obtain ⟨τ,y,z,s,t,e,h,a,b⟩ := guard
  exact P.net_zero fs (P.white_guard all s t e h a b σ)

def Setup.longTable (P : Setup G v x l f c) (fs : List (Ten.Face V)) :=
  ∃ i ∈ P.bc, 18 ≤ (fs.flatMap (P.collarAt i)).length ∧ ¬ P.hasGuard i ∧
    ∀ b, ∃ σ, σ i = b ∧ P.outerWitness fs σ i

theorem Setup.long_table (P : Setup G v x l f c)
    (bad : ¬ DoubleUse G v) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (fill : TriangleSpan (cut G v).edge) :
    P.longTable fs := by
  obtain ⟨M,α,i,sub,_,m,_,each,big,_⟩ :=
    P.paired_eighteen bad surface links fill (fun _ => false)
  refine ⟨i,sub m,big,?_,?_⟩
  · intro g
    obtain ⟨σ,_,_,w⟩ := each i m false
    exact w.1.2.1 (by
      obtain ⟨τ,y,z,s,t,e,h,a,b⟩ := g
      exact P.white_guard (P.all_live_of_bad bad) s t e h a b σ)
  intro b
  obtain ⟨σ,_,t,h⟩ := each i m b
  exact ⟨σ,t,h⟩

theorem Setup.mixed_double (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge)
    (test : ∀ i ∈ P.bc, (fs.flatMap (P.collarAt i)).length < 18 ∨ P.hasGuard i) :
    DoubleUse G v := by
  apply byContradiction
  intro bad
  obtain ⟨i,m,big,miss,_⟩ := P.long_table bad surface links fill
  exact miss ((test i m).resolve_left (Nat.not_lt.mpr big))

theorem Setup.ordered_double (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (cert : TriangleOrder (cut G v).edge)
    (test : ∀ i ∈ P.bc, (fs.flatMap (P.collarAt i)).length < 18 ∨ P.hasGuard i) :
    DoubleUse G v :=
  P.mixed_double surface links (TriangleOrder.span (H := cut G v) cert) test

theorem Setup.both_blocks_long (P : Setup G v x l f c)
    (bad : ¬ DoubleUse G v) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (fill : TriangleSpan (cut G v).edge)
    (σ : Bits G v x l c) :
    P.longTable fs ∧ mask (P.half σ) ≠ mask c ∧
    ∃ Q : Setup G v x l f (P.half σ), Q.longTable fs := by
  have hs := P.all_live_of_bad bad σ
  have Q := P.other_setup hs
  exact ⟨P.long_table bad surface links fill,(P.half_other hs).2.2,
    Q,Q.long_table bad surface links fill⟩

end Xinghan.Joint
