import SharedGauge

/-!
# 四位取等时的第五步单顶点读数

固定一张图及有向面表。假定全部初态均受阻、各自由 BC 分量的对边表
均为四步闭路、共四位、整张表上没有负自环。以下先提取密度取等的后果。
在排除 DoubleUse 的反设下再使用对侧可达性，识别中间截面的自由端。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 back5 lanePin laneSupport switchCube)
open Xinghan.Twin (K)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u z : V}

variable {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}

open Xinghan.Flux (Surface)
variable {fs : List (Ten.Face V)} {L : List (K G v x l c)}
  {j : K G v x l c}

open Xinghan.Ten (Time Stamp stamp Sparse Avoid Pair Clock recent Follows)
variable {y r w : V} {U W X Y Z : Stamp}

variable {a b d e : V}

open Xinghan.CoherentTrap (Edge fire)
variable {T : Bits G v x l c → Prop}

def Setup.tight (P : Setup G v x l f c) (fs : List (Ten.Face V)) : Prop :=
  (∀ s, P.live s) ∧ (∀ i ∈ P.bc, P.square fs i) ∧
  (∀ s, ∀ i ∈ P.bc, (P.net fs s i = 5 ↔ s i ≠ P.out s i) ∧
    (P.net fs s i = 5 ∨ P.net fs s i = 0) ∧
    P.net fs s i + P.net fs (toggleAt i s) i = 5)

theorem Setup.tight_of_four (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (sq : ∀ k ∈ P.bc, P.square fs k)
    (all : ∀ s, P.live s)
    (no : ∀ i ∈ P.bc, ∀ b, ¬ Edge P.bc P.out (fun _ => True) i b i (!b))
    (four : P.bc.length = 4) : P.tight fs := by
  have live : ∀ s, True → P.live s := fun s _ => all s
  have cl : ∀ _ : Bits G v x l c, True → ∀ _ ∈ P.bc, True := fun _ _ _ _ => trivial
  refine ⟨all,sq,?_⟩
  intro s k m
  have pos := (((P.square_density surface sq ⟨s,trivial⟩ live cl no).2 four s trivial).2 k m).1
  have add := (P.square_saturated surface sq live cl no four (σ := s) trivial).2 k m
  refine ⟨?_,?_,add⟩
  · rw [pos]; split <;> rename_i he <;> simp [he]
  · rw [pos]; split <;> simp

theorem Setup.flips_load (P : Setup G v x l f c) (tight : P.tight fs) (mi : i ∈ P.bc)
    (s : Bits G v x l c) : P.net fs s i ≠ P.net fs (toggleAt i s) i := by
  have eq := (tight.2.2 s i mi).2.2
  omega

theorem Setup.cannot_hide (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (tight : P.tight fs) (mi : i ∈ P.bc)
    (R : P.ring fs i a b d e) (div : P.divided σ a b d e) :
    tag (cut G v).edge (lanePin x l) c a = none ∧ Reach (cut G v).edge c a (x Seat.r) := by
  have mark : tag (cut G v).edge (lanePin x l) c a = none := by
    cases g : tag (cut G v).edge (lanePin x l) c a with
    | none => rfl
    | some k =>
      obtain ⟨_,zero⟩ := P.hold_zero (tight.1 σ) surface R div g
      let t := toggleAt k σ
      have z₁ := zero t (fun _ _ => rfl) (tight.1 t)
      have z₂ : P.net fs (toggleAt i t) i = 0 :=
        zero _ (fun j h => ReturnOrder.set_off _ _ (fun eq => h (eq.symm ▸ mi))) (tight.1 _)
      exact (P.flips_load tight mi t (z₁.trans z₂.symm)).elim
  have ab := (P.ring_edges surface R).1
  have way := P.rim_link (tight.1 σ) ab.1 (P.finite.2 _ _ ab.2.2.1).1
    (iff_of_true div.1 div.2.1)
  exact ⟨mark,way.resolve_left (by simp [mark])⟩

theorem Setup.half_static (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (pin : tag (cut G v).edge (lanePin x l) (P.half σ) u = none) :
    P.half τ u = P.half σ u := by
  obtain ⟨ps,ss⟩ := P.half_valid hs
  obtain ⟨pt,st⟩ := P.half_valid ht
  have cell : Cell (cut G v).edge (lanePin x l) (P.half σ) (P.half τ) :=
    ⟨pt,fun y m => (st _ m).trans (ss _ m).symm,P.half_mask ht hs⟩
  have eq := congrFun (recover ps cell) u
  simpa [realize,pin,BitFiber.read,change] using eq.symm

noncomputable def Setup.cFlag (P : Setup G v x l f c) (s : Bits G v x l c) (u : V) : Int :=
  if P.half s u = f C then 1 else 0

theorem Setup.flag_read (P : Setup G v x l f c) (h : P.live σ) (e : P.collar i u z) :
    P.atThree σ u = P.cFlag σ u := by
  simp only [Setup.cFlag,Setup.atThree,(P.mid_three h e).1]

theorem Setup.normal_ring (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (tight : P.tight fs) (mi : i ∈ P.bc) :
    ∃ s a b d e, P.net fs s i = 5 ∧ P.ring fs i a b d e ∧ P.divided s a b d e ∧
      P.half s a = f C ∧ P.half s d = f B := by
  obtain ⟨s,load⟩ : ∃ s, P.net fs s i = 5 := by
    let g : Bits G v x l c := fun _ => false
    have ⟨val,pair⟩ := (tight.2.2 g i mi).2
    exact val.elim (fun h => ⟨g,h⟩) (fun h => ⟨toggleAt i g,by omega⟩)
  have nz : P.net fs s i ≠ 0 := by omega
  have live := tight.1 s
  obtain ⟨a,b,d,e,R,div⟩ := P.ring_orient live surface (tight.2.1 i mi) nz
  obtain ⟨ab,_,de,_⟩ := P.ring_edges surface R
  have ma := P.mid_three live ab
  have md := P.mid_three live de
  rcases div.2.2.2.2.1 with h|h
  · exact ⟨s,a,b,d,e,load,R,div,ma.1.mp h.1,md.2.mp h.2⟩
  have R' := P.rotate_ring (P.rotate_ring R)
  exact ⟨s,d,e,a,b,load,R',P.ring_divided live surface R' nz div.2.2.1,
    md.1.mp h.2,ma.2.mp h.1⟩


/-- 统一一个有序对角线后，全表的净量精确等于两个第五步 C 读数之差乘五。 -/
theorem Setup.diagonal_law (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (tight : P.tight fs) (mi : i ∈ P.bc)
    (load : P.net fs σ i = 5) (R : P.ring fs i a b d e) (div : P.divided σ a b d e)
    (ca : P.half σ a = f C) (bd : P.half σ d = f B) :
    ∀ t, P.net fs t i = 5 * (P.cFlag t a - P.cFlag t d) := by
  obtain ⟨ab,_,de,_⟩ := P.ring_edges surface R
  have law (s) := P.constant_cut (tight.1 σ) (tight.1 s) surface R div
    (P.cannot_hide surface tight mi R div).1
  have base := law σ
  have neq : f B ≠ f C := fun e => nomatch P.chart.separate e
  rw [P.flag_read (tight.1 σ) ab,P.flag_read (tight.1 σ) de,load] at base
  simp only [Setup.cFlag,ca,bd,neq,↓reduceIte] at base
  have one : P.hitFour σ b - P.hitFour σ e = 1 := by omega
  intro t
  rw [law t,P.flag_read (tight.1 t) ab,P.flag_read (tight.1 t) de,one,Int.mul_one]

/-- 中间截面只允许一端自由。两端同定会使净量恒定，两端自由则可使其为负。 -/
theorem Setup.one_middle (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (tight : P.tight fs) (mi : i ∈ P.bc) (ca : P.half σ a = f C) (bd : P.half σ d = f B)
    (law : ∀ s, P.net fs s i = 5 * (P.cFlag s a - P.cFlag s d)) :
    (tag (cut G v).edge (lanePin x l) (P.half σ) a = none ∧
      ∃ k, tag (cut G v).edge (lanePin x l) (P.half σ) d = some k) ∨
    (tag (cut G v).edge (lanePin x l) (P.half σ) d = none ∧
      ∃ k, tag (cut G v).edge (lanePin x l) (P.half σ) a = some k) := by
  cases ma : tag (cut G v).edge (lanePin x l) (P.half σ) a with
  | none =>
    cases md : tag (cut G v).edge (lanePin x l) (P.half σ) d with
    | none =>
      exfalso
      apply P.flips_load tight mi σ
      rw [law,law]
      unfold Setup.cFlag
      rw [P.half_static (tight.1 σ) (tight.1 (toggleAt i σ)) ma,
          P.half_static (tight.1 σ) (tight.1 (toggleAt i σ)) md]
    | some k => exact .inl ⟨rfl,_,rfl⟩
  | some k =>
    cases md : tag (cut G v).edge (lanePin x l) (P.half σ) d with
    | none => exact .inr ⟨rfl,_,rfl⟩
    | some u =>
      obtain ⟨t,h₁,h₂⟩ := P.half_swap bad bd ca ⟨_,md⟩ ⟨_,ma⟩
      have neg := law t
      have neq : f B ≠ f C := fun e => nomatch P.chart.separate e
      simp [Setup.cFlag,h₁,h₂,neq] at neg
      have val := (tight.2.2 t i mi).2.1
      omega

def Setup.reads (P : Setup G v x l f c) (fs : List (Ten.Face V)) (i : K G v x l c)
    (u : V) : Prop :=
  (∀ s, P.half s u = f B ∨ P.half s u = f C) ∧
  (∀ s, ∃ k, tag (cut G v).edge (lanePin x l) (P.half s) u = some k) ∧
  ∀ s t, P.net fs s i = P.net fs t i ↔ P.half s u = P.half t u

theorem Setup.read_test (P : Setup G v x l f c) (tight : P.tight fs) (mi : i ∈ P.bc)
    (bc : mask (P.half σ) u = (f B).1)
    (law : ∀ s t, P.net fs s i = P.net fs t i ↔ P.cFlag s u = P.cFlag t u) :
    P.reads fs i u := by
  have ne : f B ≠ f C := fun e => nomatch P.chart.separate e
  have colors (s) : P.half s u = f B ∨ P.half s u = f C := by
    apply Fixed.two_in_one_bit _ _ _ ne P.pair
    exact (congrFun (P.half_mask (tight.1 s) (tight.1 σ)) u).trans bc
  have key (s t) : P.net fs s i = P.net fs t i ↔ P.half s u = P.half t u := by
    rw [law]
    rcases colors s with a|a <;> rcases colors t with b|b <;>
      simp [Setup.cFlag,a,b,ne,Ne.symm ne]
  refine ⟨colors,?_,key⟩
  intro s
  cases q : tag (cut G v).edge (lanePin x l) (P.half s) u with
  | some k => exact ⟨k,rfl⟩
  | none =>
    exact (P.flips_load tight mi s ((key _ _).mpr
      (P.half_static (tight.1 s) (tight.1 (toggleAt i s)) q).symm)).elim



/-- 这一个读数顶点是原四边表的对角端点。另一端在中间截面被边界钉住。 -/
theorem Setup.single_reader (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (tight : P.tight fs) (mi : i ∈ P.bc) :
    ∃ s a b d e, P.ring fs i a b d e ∧ P.divided s a b d e ∧
      Reach (cut G v).edge c a (x Seat.r) ∧
      (∀ t, P.net fs t i = 5 * (P.cFlag t a - P.cFlag t d)) ∧
      ((P.reads fs i a ∧ ∀ t, P.half t d = f B) ∨
        (P.reads fs i d ∧ ∀ t, P.half t a = f C)) := by
  obtain ⟨s,a,b,d,e,load,R,div,ca,bd⟩ := P.normal_ring surface tight mi
  have law := P.diagonal_law surface tight mi load R div ca bd
  refine ⟨s,a,b,d,e,R,div,(P.cannot_hide surface tight mi R div).2,law,?_⟩
  rcases P.one_middle bad tight mi ca bd law with ⟨fix,_⟩|⟨fix,_⟩
  · have fixed (t) := (P.half_static (tight.1 s) (tight.1 t) fix).trans ca
    refine .inr ⟨P.read_test (σ := s) tight mi (congrArg Prod.fst bd) ?_,fixed⟩
    intro y z
    have eq : P.cFlag y a = P.cFlag z a := by simp [Setup.cFlag,fixed]
    rw [law,law,eq]; omega
  · have fixed (t) := (P.half_static (tight.1 s) (tight.1 t) fix).trans bd
    refine .inl ⟨P.read_test (σ := s) tight mi ((congrArg Prod.fst ca).trans P.pair.symm) ?_,fixed⟩
    intro y z
    have eq : P.cFlag y d = P.cFlag z d := by simp [Setup.cFlag,fixed]
    rw [law,law,eq]; omega

theorem Setup.read_all (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (tight : P.tight fs) :
    ∃ z : K G v x l c → V, ∀ i ∈ P.bc, P.reads fs i (z i) := by
  have select (i) : ∃ u, i ∈ P.bc → P.reads fs i u := by
    by_cases m : i ∈ P.bc
    · obtain ⟨_,a,_,d,_,_,_,_,_,cases⟩ := P.single_reader bad surface tight m
      exact cases.elim (fun k => ⟨a,fun _ => k.1⟩) (fun k => ⟨d,fun _ => k.1⟩)
    exact ⟨v,fun h => (m h).elim⟩
  exact ⟨fun i => choose (select i),fun i => choose_spec (select i)⟩


end Xinghan.Joint
