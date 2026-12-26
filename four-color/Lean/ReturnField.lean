import ReturnFlux

/-!
# 十步环绕在实际翻转分量上的分布

给定实际五轮，先用自由分量的名字标记翻转点。所有未被标记的点都有
十时刻圆。每个标记分量的三角面对边均在 AD 一侧。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 back5 lanePin laneSupport switchCube)
open Xinghan.Twin (K)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u z : V}

variable {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}

open Xinghan.Ten (Clock tape stamp winding)
open Xinghan.Flux (Surface Integrates Peel)

noncomputable def Setup.hole (P : Setup G v x l f c) (σ : Bits G v x l c) (a : V) :=
  (P.owner a).bind fun i => if P.out σ i = σ i then none else some i

noncomputable def Setup.history (P : Setup G v x l f c) (σ : Bits G v x l c) :=
  tape G v x f (P.start σ) (P.half σ)

noncomputable def Setup.weight (P : Setup G v x l f c) (σ : Bits G v x l c) (b d : V) :=
  winding (stamp (P.history σ b)) (stamp (P.history σ d))

theorem Setup.hole_iff (P : Setup G v x l f c) :
    P.hole σ u = some i ↔ P.owner u = some i ∧ P.out σ i ≠ σ i := by
  cases h : P.owner u with
  | none => simp [Setup.hole,h]
  | some j =>
    simp only [Setup.hole,h,Option.bind_some,Option.some.injEq]
    split <;> simp_all <;> rintro rfl <;> assumption

theorem Setup.owners_along (P : Setup G v x l f c) (h : P.owner u = some i)
    (e : (cut G v).edge u z) (bit : mask c z = (f B).1) : P.owner z = some i := by
  obtain ⟨a,b⟩ := P.owner_tag h
  have path : Reach (cut G v).edge c u z :=
    (here _ _ _).step (.inl ⟨e,a.trans bit.symm⟩) trivial
  simp [Setup.owner,bit,← tag_eq (lanePin x l) path,b]

theorem Setup.coherent (P : Setup G v x l f c) (σ : Bits G v x l c) :
    Flux.Coherent (cut G v).edge (P.hole σ) := by
  intro a b i j e hi hj
  have aa := (P.hole_iff.mp hi).1
  have bb := (P.hole_iff.mp hj).1
  exact Option.some.inj ((P.owners_along aa e (P.owner_tag bb).1).symm.trans bb)

theorem Setup.outside (P : Setup G v x l f c) (h : P.live σ)
    (ok : P.hole σ u = none) (j : Ink) (bc : j = B ∨ j = C) :
    P.last σ u = f j ↔ P.start σ u = f j := by
  rw [← P.out_exact h]
  have bj : (f j).1 = (f B).1 := by
    rcases bc with rfl|rfl
    · rfl
    · exact P.pair.symm
  by_cases bit : mask c u = (f B).1
  · cases g : tag (cut G v).edge (lanePin x l) c u with
    | none => simp [Setup.start,realize,g,BitFiber.read]
    | some k =>
      have eq : P.out σ k = σ k := by
        apply byContradiction
        intro ne
        have a := (P.hole_iff (σ := σ) (u := u) (i := k)).mpr ⟨by simp [Setup.owner,bit,g],ne⟩
        simp [ok] at a
      rw [(P.bit_eq g).mpr eq]
  · have away (τ) (a : P.start τ u = f j) : False := bit ((congrArg Prod.fst a).trans bj)
    exact ⟨fun a => (away _ a).elim,fun a => (away _ a).elim⟩

theorem Setup.local_clock (P : Setup G v x l f c) (h : P.live σ)
    (ok : P.hole σ u = none) (mem : u ∈ l) : Clock (P.history σ u) := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  have chd := Twin.chart_of_same ch sd
  refine Ten.weave_clock
    (fun n hn => Ten.links (Fixed.role5_step P.wheel s.1 ch h.1 u n hn))
    (fun n hn => Ten.links (Fixed.role5_step P.wheel hd chd h.2 u n hn))
    (Ten.role_join P.wheel hd chd h.2 rfl mem) ?_
  have a : f (Fixed.runRole G v x f (P.start σ) 0 u) = P.start σ u :=
    Fixed.role5_spec P.wheel s.1 ch h.1 0 (by decide) u
  have b : f (Fixed.runRole G v x f (P.half σ) 5 u) = P.last σ u := (ite_eq_left mem).symm
  have eq (j : Ink) (g : j = B ∨ j = C) :
      Fixed.runRole G v x f (P.half σ) 5 u = j ↔ Fixed.runRole G v x f (P.start σ) 0 u = j := by
    have vj := P.outside h ok j g
    rw [← a,← b] at vj
    exact ⟨fun ne => ch.separate (vj.mp (congrArg f ne)),
      fun ne => ch.separate (vj.mpr (congrArg f ne))⟩
  exact ⟨eq B (.inl rfl),eq C (.inr rfl)⟩


theorem Setup.weight_skew (P : Setup G v x l f c) (σ : Bits G v x l c) (a b : V) :
    P.weight σ a b = - P.weight σ b a := Ten.integer_lift.skew _ _

theorem Setup.weight_flat (P : Setup G v x l f c) (h : P.live σ) :
    Flux.FlatOutside (cut G v).edge (P.hole σ) (P.weight σ) := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  have chd := Twin.chart_of_same ch sd
  intro a b d ab bd da ha hb hd'
  have ca := P.local_clock h ha (P.finite.2 a b ab).1
  have cb := P.local_clock h hb (P.finite.2 b d bd).1
  have cd := P.local_clock h hd' (P.finite.2 d a da).1
  exact Ten.face_zero ⟨ca.sparse,cb.sparse,cd.sparse,
    ca.pair cb (Ten.tape_edge P.wheel s.1 ch h.1 hd chd h.2 ab),
    cb.pair cd (Ten.tape_edge P.wheel s.1 ch h.1 hd chd h.2 bd),
    cd.pair ca (Ten.tape_edge P.wheel s.1 ch h.1 hd chd h.2 da)⟩

theorem Setup.balance (P : Setup G v x l f c) (h : P.live σ)
    {fs : List (Ten.Face V)} (surface : Surface (cut G v).edge x fs)
    (φ : K G v x l c → V → Int) :
    (fs.map (Flux.charge (P.hole σ) (P.weight σ) φ)).sum = 10 := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  have chd := Twin.chart_of_same ch sd
  refine Flux.flux_ten surface (P.coherent σ) (P.weight_flat h) ?_ (P.weight_skew σ)
    (Ten.integer_lift.outer_ten (fun u => stamp (P.history σ u))
      (Ten.tape_rim P.wheel s.1 ch h.1 hd chd h.2)) φ
  intro j
  have pin : lanePin x l (x j) := .inr ⟨j,rfl⟩
  simp [Setup.hole,Setup.owner,tag_pin _ _ pin]

/-- 固定首位读数后，所有可能的三角面对边。此关系不依赖轨迹或开关串。 -/
def Setup.collar (P : Setup G v x l f c) (i : K G v x l c) (b d : V) :=
  mask c b ≠ (f B).1 ∧ mask c d ≠ (f B).1 ∧ (cut G v).edge b d ∧
    ∃ a, P.owner a = some i ∧ (cut G v).edge a b ∧ (cut G v).edge d a

theorem Setup.across (P : Setup G v x l f c) {a b d : V}
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (ha : P.hole σ a = some i) (hb : P.hole σ b = none) (hd : P.hole σ d = none) :
    P.collar i b d := by
  obtain ⟨ha',flip⟩ := P.hole_iff.mp ha
  have opposite (u : V) (e : (cut G v).edge a u) (out : P.hole σ u = none)
      (eq : mask c u = (f B).1) : False := by
    have same := (P.hole_iff (σ := σ)).mpr ⟨P.owners_along ha' e eq,flip⟩
    simp [out] at same
  exact ⟨opposite b ab hb,opposite d ((cut G v).symm da) hd,bd,a,ha',ab,da⟩

/-- 至少一个实际翻转的分量，其 AD 对边上的时间权不可能来自单值顶点势。 -/
theorem Setup.charged_flip (P : Setup G v x l f c) (disk : Ten.Disk (cut G v).edge x)
    (h : P.live σ) :
    ∃ i ∈ P.bc, P.out σ i ≠ σ i ∧ ¬ Integrates (P.collar i) (P.weight σ) := by
  obtain ⟨fs,surface⟩ := Flux.surface_iff.mp disk
  apply byContradiction
  intro no
  have choose_pot (i) : ∃ ψ : V → Int, i ∈ P.bc → P.out σ i ≠ σ i →
      ∀ b d, P.collar i b d → P.weight σ b d = ψ d - ψ b := by
    by_cases both : i ∈ P.bc ∧ P.out σ i ≠ σ i
    · have pot : Integrates (P.collar i) (P.weight σ) :=
        byContradiction fun z => no ⟨i,both.1,both.2,z⟩
      obtain ⟨ψ,k⟩ := pot
      exact ⟨ψ,fun _ _ => k⟩
    exact ⟨fun _ => 0,fun hi ne => (both ⟨hi,ne⟩).elim⟩
  let φ := fun i => choose (choose_pot i)
  have zero : (fs.map (Flux.charge (P.hole σ) (P.weight σ) φ)).sum = 0 := by
    apply Flux.cancels surface
    intro a b d i ab bd da ha hb hd
    obtain ⟨aa,flip⟩ := P.hole_iff.mp ha
    exact choose_spec (choose_pot i) (P.bc_iff.mpr ⟨a,aa⟩) flip b d
      (P.across ab bd da ha hb hd)
  rw [P.balance h surface φ] at zero
  contradiction

noncomputable def Setup.core (P : Setup G v x l f c) :=
  P.bc.filter (fun i => decide (¬ Peel (P.collar i)))

theorem Setup.core_flip (P : Setup G v x l f c) (disk : Ten.Disk (cut G v).edge x)
    (h : P.live σ) : ∃ i ∈ P.core, P.out σ i ≠ σ i := by
  obtain ⟨i,m,ne,nonint⟩ := P.charged_flip disk h
  exact ⟨i,List.mem_filter.mpr ⟨m,decide_eq_true (fun leaf =>
    nonint (Flux.Peel.integrates leaf (P.weight_skew σ)))⟩,ne⟩


end Xinghan.Joint
