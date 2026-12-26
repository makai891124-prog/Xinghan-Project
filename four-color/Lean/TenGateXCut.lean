import TenGateXAll

/-!
# 同时删去任意多个自由分量后，一个分量必须提供两个方向

把一个横向二色区域和边界隔开，隔断处只允许删去同一侧的自由分量。
若每个分量只用一色接触该区域，就把所有接触同时翻到不可用的一色，
于是整个区域变成不接触边界的横向分量。路径可以合并，论证不配对路径。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two Link Walk switchAt)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit Stuck5 Good)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)}

variable {R : V → Prop} {S : K G v x l c → Prop} {p q : Color} {u y z : V}

def Setup.removedAt (_P : Setup G v x l f c) (S : K G v x l c → Prop) (y : V) : Prop :=
  ∃ i, S i ∧ i.val y

def Setup.contactAt (_P : Setup G v x l f c) (R : V → Prop) (i : K G v x l c) (y : V) : Prop :=
  i.val y ∧ ∃ u, R u ∧ (cut G v).edge u y

structure Setup.Separated (P : Setup G v x l f c) (σ : Bits G v x l c)
    (p q : Color) (S : K G v x l c → Prop) (R : V → Prop) : Prop where
  cross : p.1 ≠ q.1
  side : ∀ y, P.removedAt S y → mask c y = q.1
  nonempty : ∃ u, R u
  inside : ∀ u, R u → ¬ lanePin x l u ∧ ¬ P.removedAt S u ∧ Two (P.start σ) p q u
  frontier : ∀ u y, R u → (cut G v).edge u y → ¬ P.removedAt S y →
    Two (P.start σ) p q y → R y

theorem Setup.separated_contact (P : Setup G v x l f c) (hs : P.live σ)
    (sep : P.Separated τ p q S R) (r : Bits G v x l c)
    (same : ∀ k, ¬ S k → τ k = r k) : ∃ k, S k ∧ ∃ y, P.contactAt R k y ∧ P.start r y = q := by
  have agree (w) (off : ¬ P.removedAt S w) : P.start τ w = P.start r w := by
    cases e : tag (cut G v).edge (lanePin x l) c w with
    | none => exact P.locked e
    | some i => exact (P.bit_eq e).mpr (same i (fun s => off ⟨i,s,(tag_mem_iff i w).mp e⟩))
  have validR := valid (pin := lanePin x l) P.proper r
  obtain ⟨z,m⟩ := sep.nonempty
  obtain ⟨interior,kept,two⟩ := sep.inside z m
  have ac : Two (P.start r) p q z := by unfold Two; rw [← agree z kept]; exact two
  obtain ⟨j,path⟩ := P.all_pinned hs validR.1 validR.2.1 p q sep.cross z
    (Fixed.laneSupport x l z interior) ac
  apply byContradiction
  intro no
  have stay {w} (walk : Link (cut G v).edge (P.start r) p q z w) : R w := by
    induction walk with
    | start => exact m
    | @step a b _ adj yes ih =>
      have edge := Reduction.undirect (G := cut G v) adj
      by_cases h : P.removedAt S b
      · have notp : P.start r b ≠ p :=
          fun eq => sep.cross ((congrArg Prod.fst eq).symm.trans (sep.side b h))
        obtain ⟨k,sk,bk⟩ := h
        exact (no ⟨k,sk,b,⟨bk,a,ih,edge⟩,yes.resolve_left notp⟩).elim
      · apply sep.frontier _ _ ih edge h
        unfold Two
        rw [agree b h]
        exact yes
  exact (sep.inside _ (stay path)).1 (.inr ⟨j,rfl⟩)

/-- 从切口反推同一个自由分量上的异色接触对。允许两次接触发生在同一个外点。 -/
theorem Setup.separated_pair (P : Setup G v x l f c) (hs : P.live σ)
    (sep : P.Separated τ p q S R) :
    ∃ k, S k ∧ ∃ y z, P.contactAt R k y ∧ P.contactAt R k z ∧
      P.start τ y = q ∧ P.start τ z ≠ q := by
  let openAt (k) := S k ∧ ∃ y, P.contactAt R k y ∧ P.start τ y = q
  let r (k) := if openAt k then !(τ k) else τ k
  have fixed (k) (off : ¬ S k) : τ k = r k := by simp [r,openAt,off]
  obtain ⟨k,sk,z,cz,qz⟩ := P.separated_contact hs sep r fixed
  have eq := P.bit_eq (σ := τ) (τ := r) (tag_of_mem k cz.1)
  have change : openAt k := by
    apply byContradiction
    intro n
    exact n ⟨sk,z,cz,(eq.mpr (by simp [r,n])).trans qz⟩
  obtain ⟨y,cy,qy⟩ := change.2
  exact ⟨k,sk,y,z,cy,cz,qy,fun e => by
    have fix := eq.mp (e.trans qz.symm)
    simp [r,change] at fix⟩

theorem Setup.anchored_or_pair (P : Setup G v x l f c) (hs : P.live σ)
    (r : Bits G v x l c) (inside : ¬ lanePin x l u) (opp : mask c u ≠ q.1) :
    (∃ y, (cut G v).edge u y ∧ tag (cut G v).edge (lanePin x l) c y = none ∧ P.start r y = q) ∨
      ∃ (k : K G v x l c) (y z : V), (cut G v).edge u y ∧ (cut G v).edge u z ∧ y ≠ z ∧
        k.val y ∧ k.val z ∧ P.start r y = q ∧ P.start r z ≠ q := by
  let chosen := fun k : K G v x l c => ∀ w, k.val w → mask c w = q.1
  have side (w) (h : P.removedAt chosen w) : mask c w = q.1 := by
    obtain ⟨_,selected,hw⟩ := h
    exact selected w hw
  apply or_iff_not_imp_left.mpr
  intro no
  have ok := valid (pin := lanePin x l) P.proper r
  have sep : P.Separated r (P.start r u) q chosen (fun w => w = u) := by
    refine ⟨opp,side,⟨u,rfl⟩,?_,?_⟩
    · rintro _ rfl
      exact ⟨inside,fun h => opp (side _ h),.inl rfl⟩
    · rintro _ w rfl edge off two
      have wq : P.start r w = q := two.resolve_left (Ne.symm (ok.1 _ w edge))
      cases ht : tag (cut G v).edge (lanePin x l) c w with
      | none => exact (no ⟨w,edge,ht,wq⟩).elim
      | some k =>
        have mem := (tag_mem_iff k w).mp ht
        refine (off ⟨k,?_,mem⟩).elim
        intro b mb
        obtain ⟨_,_,hk⟩ := k.property
        rw [hk] at mem mb
        have eq : mask c w = q.1 := by
          change (P.start r w).1 = q.1
          rw [wq]
        exact (mask_along mb).symm.trans ((mask_along mem).trans eq)
  obtain ⟨k,_,y,z,⟨my,_,rfl,ey⟩,⟨mz,_,rfl,ez⟩,qy,qz⟩ := P.separated_pair hs sep
  exact ⟨k,y,z,ey,ez,fun e => qz (e ▸ qy),my,mz,qy,qz⟩

/-- 任一未固定顶点都有两个异侧邻点。两个邻点的方向相反，
而且或同属一个自由分量，或同时由边界固定。 -/
theorem Setup.twin_neighbors (P : Setup G v x l f c) (hs : P.live σ)
    (r : Bits G v x l c) (inside : ¬ lanePin x l u) :
    ∃ y z, (cut G v).edge u y ∧ (cut G v).edge u z ∧
      tag (cut G v).edge (lanePin x l) c y = tag (cut G v).edge (lanePin x l) c z ∧
      mask c u ≠ mask c y ∧ mask c u ≠ mask c z ∧ P.start r y ≠ P.start r z := by
  let s := !(mask c u)
  have aux (j : Bool) :
      (∃ y, (cut G v).edge u y ∧ tag (cut G v).edge (lanePin x l) c y = none ∧
        P.start r y = (s,j)) ∨
      ∃ y z, (cut G v).edge u y ∧ (cut G v).edge u z ∧
        tag (cut G v).edge (lanePin x l) c y = tag (cut G v).edge (lanePin x l) c z ∧
        mask c u ≠ mask c y ∧ mask c u ≠ mask c z ∧ P.start r y ≠ P.start r z := by
    have side : mask c u ≠ s := by simp [s]
    rcases P.anchored_or_pair hs r inside (q := (s,j)) side with pin|⟨k,y,z,ey,ez,_,my,mz,qy,qz⟩
    · exact .inl pin
    have ny : mask c u ≠ mask c y := by
      change mask c u ≠ (P.start r y).1
      rw [qy]
      exact side
    have ne := (tag_of_mem k my).trans (tag_of_mem k mz).symm
    obtain ⟨_,_,hk⟩ := k.property
    rw [hk] at my mz
    have nz : mask c u ≠ mask c z := by rw [← mask_along mz,mask_along my]; exact ny
    exact .inr ⟨y,z,ey,ez,ne,ny,nz,fun e => qz (e.symm.trans qy)⟩
  rcases aux false with ⟨y,ey,py,cy⟩|res
  · rcases aux true with ⟨z,ez,pz,cz⟩|res
    · refine ⟨y,z,ey,ez,py.trans pz.symm,?_,?_,?_⟩
      · change mask c u ≠ (P.start r y).1
        simp [cy,s]
      · change mask c u ≠ (P.start r z).1
        simp [cz,s]
      · simp [cy,cz]
    · exact res
  · exact res

end Xinghan.Joint
