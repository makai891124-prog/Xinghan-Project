import SharedJoint

/-!
# 顶点的邻点按三角面相连时，根分量进不去

若一个顶点同时邻接分量内外，沿它的邻点找到一次内外转换，
就得到以这个顶点为端点的一条对边。这样能把四角未命中的条件
沿整条真实根路径传递下去。这里显式要求顶点的邻点在面表中相连。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Fixed (runHit lanePin)
open Xinghan.Ten (Face stamp)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {i : K G v x l c} {σ : Bits G v x l c}
  {fs : List (Face V)} {a b d e u z w : V}

def CyclicFace (fs : List (Face V)) (u z w : V) : Prop :=
  (u,z,w) ∈ fs ∨ (z,w,u) ∈ fs ∨ (w,u,z) ∈ fs

/-- 对每个顶点，将它的所有邻点任分成两个非空集合，
    总有一个面以这两个集合中的各一个点为另外两角。 -/
def ConnectedLinks (E : V → V → Prop) (fs : List (Face V)) : Prop :=
  ∀ z (S : V → Prop), (∃ u, E z u ∧ S u) → (∃ w, E z w ∧ ¬ S w) →
    ∃ u w, S u ∧ ¬ S w ∧ (CyclicFace fs u z w ∨ CyclicFace fs u w z)

theorem Setup.link_edge (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (face : CyclicFace fs u z w) (inside : P.owner u = some i)
    (outside : P.owner z ≠ some i) (other : P.owner w ≠ some i) :
    (z,w) ∈ fs.flatMap (P.collarAt i) := by
  have edges : (cut G v).edge u z ∧ (cut G v).edge w u := by
    rcases face with m|m|m
    · exact ⟨(surface.1 _ m).1,(surface.1 _ m).2.2⟩
    · exact ⟨(surface.1 _ m).2.2,(surface.1 _ m).2.1⟩
    · exact ⟨(surface.1 _ m).2.1,(surface.1 _ m).1⟩
  have off {t} (h : (cut G v).edge u t) (no : P.owner t ≠ some i) : P.owner t = none := by
    cases g : P.owner t with
    | none => rfl
    | some _ => exact (no (P.owners_along inside h (P.owner_tag g).1)).elim
  have yes : (z,w) ∈ P.oppositeAt i u z w := by
    simp [Setup.oppositeAt,inside,off edges.1 outside,off ((cut G v).symm edges.2) other]
  apply List.mem_flatMap.mpr
  rcases face with m|m|m
  · exact ⟨_,m,by simp [Setup.collarAt,yes]⟩
  · exact ⟨_,m,by simp [Setup.collarAt,yes]⟩
  · exact ⟨_,m,by simp [Setup.collarAt,yes]⟩

/-- 在分量外但同时邻接内外的顶点属于四角之一。 -/
theorem Setup.link_corner (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (R : P.ring fs i a b d e)
    (outside : P.owner z ≠ some i) (inner : ∃ u, (cut G v).edge z u ∧ P.owner u = some i)
    (other : ∃ w, (cut G v).edge z w ∧ P.owner w ≠ some i) :
    z = a ∨ z = b ∨ z = d ∨ z = e := by
  obtain ⟨r,t,yes,no,h⟩ := links z (fun y => P.owner y = some i) inner other
  rcases h with h|h
  · have edge := R.mem_iff.mp (P.link_edge surface h yes outside no)
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at edge
    exact edge.imp And.left (Or.imp And.left (Or.imp And.left And.left))
  · have edge := R.mem_iff.mp (P.link_edge surface h yes no outside)
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at edge
    rcases edge with h|h|h|h
    · exact .inr (.inl h.2)
    · exact .inr (.inr (.inl h.2))
    · exact .inr (.inr (.inr h.2))
    · exact .inl h.2

theorem Setup.third_corners (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring fs i a b d e)
    (div : P.divided σ a b d e) (corner : z = a ∨ z = b ∨ z = d ∨ z = e) :
    ¬ runHit G v x f (P.start σ) 3 z := by
  obtain ⟨ab,bd,de,ea⟩ := P.ring_edges surface R
  obtain ⟨a₀,_,d₀,_,mid,_⟩ := div
  have miss {r} (rd : stamp (P.history σ r) 3) :
      ¬ runHit G v x f (P.start σ) 3 r := by
    intro hit
    change P.history σ r 3 = D at rd
    rcases Roles.touched (P.step_three hs r) hit with h|h <;> simp [rd] at h
  have pass {r t} (edge : P.collar i r t)
      (r₀ : stamp (P.history σ r) 0) (r₄ : stamp (P.history σ r) 4) :
      ¬ runHit G v x f (P.start σ) 3 r ∧
      ∀ y, (cut G v).edge y r → ¬ runHit G v x f (P.start σ) 3 y := by
    have go := P.step_three hs r
    change P.history σ r 4 = D at r₄
    have notC : P.history σ r 3 ≠ C := by
      have clock := P.collar_clock hs edge
      intro hc
      exact (clock.sparse 0 r₀).1 ((clock.marks 1).1.mp hc)
    have untouched : ¬ runHit G v x f (P.start σ) 3 r := by
      intro hit
      rcases Roles.touched go hit with h|h
      · simp [r₄] at h
      · exact notC h.1
    have eq : P.history σ r 4 = Shadow.rev (P.history σ r 3) := by
      simpa [Roles.Step,untouched] using go
    have ac : P.history σ r 3 = A := by
      rw [r₄] at eq
      cases q : P.history σ r 3 <;> simp [q,Shadow.rev] at eq ⊢
    exact ⟨untouched,fun _ yr h => untouched (P.adj_hits hs 3 (by decide) yr (.inl ac) h)⟩
  rcases mid with h|h
  · obtain ⟨m,n⟩ := pass de d₀ h.2
    rcases corner with rfl|rfl|rfl|rfl
    · exact miss h.1
    · exact n _ bd.2.2.1
    · exact m
    · exact n _ ((cut G v).symm de.2.2.1)
  · obtain ⟨m,n⟩ := pass ab a₀ h.1
    rcases corner with rfl|rfl|rfl|rfl
    · exact m
    · exact n _ ((cut G v).symm ab.2.2.1)
    · exact miss h.2
    · exact n _ ea.2.2.1

/-- 由根沿任一命中路径走，当前点和它的所有邻点都在分量外。 -/
theorem Setup.third_outside (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (R : P.ring fs i a b d e) (div : P.divided σ a b d e)
    (hit : runHit G v x f (P.start σ) 3 z) :
    P.owner z ≠ some i ∧ ∀ u, (cut G v).edge z u → P.owner u ≠ some i := by
  have rim (j) : P.owner (x j) ≠ some i := by
    have pin : lanePin x l (x j) := .inr ⟨j,rfl⟩
    simp [Setup.owner,tag_pin _ _ pin]
  have next {t r} (path : runHit G v x f (P.start σ) 3 t)
      (out : P.owner t ≠ some i) (tr : (cut G v).edge t r) (off : P.owner r ≠ some i) :
      P.owner t ≠ some i ∧ ∀ u, (cut G v).edge t u → P.owner u ≠ some i := by
    refine ⟨out,fun y ty my => ?_⟩
    have corner := P.link_corner surface links R out ⟨y,ty,my⟩ ⟨r,tr,off⟩
    exact P.third_corners hs surface R div corner path
  induction hit with
  | start h =>
    exact next (.start h) (rim (Fixed.turn 3)) (P.wheel.edge _) (rim _)
  | step prev edge valid ih =>
    have ed := edge.elim id (cut G v).symm
    exact next (prev.step edge valid) (ih.2 _ ed) ((cut G v).symm ed) ih.1

theorem Setup.ring_owner (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (R : P.ring fs i a b d e)
    (mem : i.val u) : P.owner u = some i := by
  obtain ⟨r,own,_⟩ := (P.ring_edges surface R).1.2.2.2
  have bit := P.bc_member (P.bc_iff.mpr ⟨r,own⟩) mem
  simp [Setup.owner,bit,tag_of_mem i mem]

theorem Setup.no_entry (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (R : P.ring fs i a b d e) (div : P.divided σ a b d e) (mem : i.val u) :
    ¬ runHit G v x f (P.start σ) 3 u :=
  fun hit => (P.third_outside hs surface links R div hit).1 (P.ring_owner surface R mem)

theorem Setup.no_entry_neighbor (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (R : P.ring fs i a b d e) (div : P.divided σ a b d e) (mem : i.val u)
    (edge : (cut G v).edge u z) : ¬ runHit G v x f (P.start σ) 3 z :=
  fun hit => (P.third_outside hs surface links R div hit).2 _ ((cut G v).symm edge)
    (P.ring_owner surface R mem)

end Xinghan.Joint
