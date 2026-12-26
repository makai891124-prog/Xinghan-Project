import SixRing

/-!
# 反向边对不能单独提供入口

门是某个分量对边表里的无向边。在同一有向边只能对应一个第三点时，
若顶点 z 附近的门全都双向占用，那么 z 的任何外邻点都必须与 z 成门。
这排除了一个根路径仅从已抵消的孤立门进入的可能。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (Edge Face stamp Time)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e g h : V}
  {P : Setup G v x l f c} {σ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Face V)}

open Xinghan.BitFiber
open Xinghan.Fixed (runHit lanePin)
open Xinghan.Shadow.Ink
variable {u z w : V}

/-- 同向经过同一条边的三角面，第三点须一致。 -/
def UniqueSides (fs : List (Face V)) : Prop :=
  ∀ u z y w, CyclicFace fs u z y → CyclicFace fs u z w → y = w

def Setup.gateAt (P : Setup G v x l f c) (fs : List (Face V)) (i : K G v x l c)
    (z w : V) : Prop :=
  (z,w) ∈ fs.flatMap (P.collarAt i) ∨ (w,z) ∈ fs.flatMap (P.collarAt i)

theorem Setup.collar_owner_face (P : Setup G v x l f c)
    (m : (z,w) ∈ fs.flatMap (P.collarAt i)) :
    ∃ y, P.owner y = some i ∧ CyclicFace fs z w y := by
  obtain ⟨⟨a,b,d⟩,face,hit⟩ := List.mem_flatMap.mp m
  have find {p q r : V} (cy : CyclicFace fs q r p)
      (e : (z,w) ∈ P.oppositeAt i p q r) :
      ∃ y, P.owner y = some i ∧ CyclicFace fs z w y := by
    unfold Setup.oppositeAt at e
    split at e
    next ok =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
      exact ⟨p,ok.1,cy⟩
    next => contradiction
  simp only [Setup.collarAt,List.mem_append] at hit
  rcases hit with (e|e)|e
  · exact find (.inr (.inr face)) e
  · exact find (.inr (.inl face)) e
  · exact find (.inl face) e

/-- z 有内邻点。若所有门都双向占用，则任一外邻点都是门的另一端。 -/
theorem Setup.reverse_gate (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (unique : UniqueSides fs) (out : P.owner z ≠ some i)
    (inner : ∃ y, (cut G v).edge z y ∧ P.owner y = some i)
    (both : ∀ t, P.gateAt fs i z t →
      (z,t) ∈ fs.flatMap (P.collarAt i) ∧ (t,z) ∈ fs.flatMap (P.collarAt i))
    (edge : (cut G v).edge z w) (other : P.owner w ≠ some i) :
    P.gateAt fs i z w := by
  apply byContradiction
  intro no
  obtain ⟨y,zy,inside⟩ := inner
  obtain ⟨r,t,src,dst,face⟩ := links z (fun p => P.owner p = some i ∨ P.gateAt fs i z p)
    ⟨y,zy,.inl inside⟩ ⟨w,edge,not_or.mpr ⟨other,no⟩⟩
  have off := not_or.mp dst
  rcases src with src|src
  · rcases face with f₁|f₂
    · exact off.2 (.inl (P.link_edge surface f₁ src out off.1))
    · exact off.2 (.inr (P.link_edge surface f₂ src off.1 out))
  · obtain ⟨a,b⟩ := both r src
    rcases face with f₁|f₂
    · obtain ⟨y,own,cy⟩ := P.collar_owner_face b
      exact off.1 ((unique r z t y f₁ cy) ▸ own)
    · obtain ⟨y,own,cy⟩ := P.collar_owner_face a
      have link : CyclicFace fs z r t := f₂.elim (fun m => .inr (.inl m))
        (fun m => m.elim (fun k => .inr (.inr k)) Or.inl)
      exact off.1 ((unique z r t y link cy) ▸ own)


def Setup.exposed (P : Setup G v x l f c) (fs : List (Face V)) (i : K G v x l c) (z : V) :=
  (∃ w, P.gateAt fs i z w ∧ ¬ ((z,w) ∈ fs.flatMap (P.collarAt i) ∧
    (w,z) ∈ fs.flatMap (P.collarAt i))) ∨
  (∃ w t, P.gateAt fs i z w ∧ P.gateAt fs i z t ∧ w ≠ t)

/-- 首次进入闭邻域的点，须有单向门或至少两个不同的门。
    该论证只用路径从边界出发，与时刻无关。 -/
theorem Setup.entry_from_rim (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (unique : UniqueSides fs) (mi : i ∈ P.bc)
    (entry : ∃ u, P.nearby i u ∧ runHit G v x f (P.start σ) 3 u) :
    ∃ z, runHit G v x f (P.start σ) 3 z ∧ P.exposed fs i z := by
  apply byContradiction
  intro no
  have rim (j) : P.owner (x j) ≠ some i := by
    have pin : lanePin x l (x j) := .inr ⟨j,rfl⟩
    simp [Setup.owner,tag_pin _ _ pin]
  have gates {t r} (path : runHit G v x f (P.start σ) 3 t)
      (out : P.owner t ≠ some i) (tr : (cut G v).edge t r) (off : P.owner r ≠ some i)
      (inn : ∃ y, (cut G v).edge t y ∧ P.owner y = some i) :
      P.gateAt fs i t r :=
    P.reverse_gate surface links unique out inn
      (fun w m => byContradiction fun n => no ⟨t,path,.inl ⟨w,m,n⟩⟩) tr off
  have safe {t} (hit : runHit G v x f (P.start σ) 3 t) :
      P.owner t ≠ some i ∧ ∀ y, (cut G v).edge t y → P.owner y ≠ some i := by
    induction hit with
    | start ok =>
      refine ⟨rim _,fun y ty my => ?_⟩
      have start : runHit G v x f (P.start σ) 3 (x Seat.t) := .start ok
      have p := gates start (rim _) (P.wheel.edge Seat.t) (rim _) ⟨y,ty,my⟩
      have s := gates start (rim _) ((cut G v).symm (P.wheel.edge Seat.s)) (rim _) ⟨y,ty,my⟩
      have diff : x Seat.p ≠ x Seat.s := fun eq =>
        (List.nodup_cons.mp P.wheel.rim.1).1 (by simp [eq])
      exact no ⟨_,start,.inr ⟨_,_,p,s,diff⟩⟩
    | step prev adj ok ih =>
      have edge := adj.elim id (cut G v).symm
      have out := ih.2 _ edge
      refine ⟨out,fun y ty my => ?_⟩
      have back := gates (prev.step adj ok) out ((cut G v).symm edge) ih.1 ⟨y,ty,my⟩
      have collar := back.elim (P.mem_collar surface) (fun m => P.collar_symm (P.mem_collar surface m))
      obtain ⟨w,own,_,adjacent⟩ := collar.2.2.2
      exact ih.2 _ adjacent own
  have own {u} (m : i.val u) : P.owner u = some i := by
    simp [Setup.owner,P.bc_member mi m,tag_of_mem i m]
  obtain ⟨z,near,hit⟩ := entry
  rcases near with m|⟨y,m,e⟩
  · exact (safe hit).1 (own m)
  · exact (safe hit).2 _ ((cut G v).symm e) (own m)

theorem Setup.split6_corner (R : P.split6 fs i a b d e g h)
    (portal : P.exposed fs i z) : z = a ∨ z = b ∨ z = d ∨ z = e := by
  apply byContradiction
  intro no
  have last {t} (gate : P.gateAt fs i z t) : (z = g ∧ t = h) ∨ (z = h ∧ t = g) := by
    rcases gate with m|m <;> rw [R.mem_iff] at m <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m <;>
      rcases m with m|m|m|m|m|m
    · exact (no (.inl m.1)).elim
    · exact (no (.inr (.inl m.1))).elim
    · exact (no (.inr (.inr (.inl m.1)))).elim
    · exact (no (.inr (.inr (.inr m.1)))).elim
    · exact .inl m
    · exact .inr m
    · exact (no (.inr (.inl m.2))).elim
    · exact (no (.inr (.inr (.inl m.2)))).elim
    · exact (no (.inr (.inr (.inr m.2)))).elim
    · exact (no (.inl m.2)).elim
    · exact .inr m.symm
    · exact .inl m.symm
  rcases portal with ⟨w,m,fail⟩|⟨w,t,m,n,diff⟩
  · apply fail
    rw [R.mem_iff,R.mem_iff]
    rcases last m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · apply diff
    rcases last m with ⟨p,q⟩|⟨p,q⟩ <;> rcases last n with ⟨r,s⟩|⟨r,s⟩ <;>
      exact q.trans (by simp_all)


theorem Setup.split6_seven (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.split6 fs i a b d e g h)
    (nz : P.net fs σ i ≠ 0) (a₀ : stamp (P.history σ a) 0) :
    stamp (P.history σ a) 7 := by
  obtain ⟨ab,bd,de,ea,_⟩ := P.split6_edges surface R
  have go : P.out σ i ≠ σ i := fun eq => nz (P.net_zero fs eq)
  apply byContradiction
  intro off
  have uv := P.collar_pair hs ab
  have vw := P.collar_pair hs bd
  have wx := P.collar_pair hs de
  have xu := P.collar_pair hs ea
  have au := P.collar_avoid hs ab
  have av := P.collar_avoid hs bd
  have aw := P.collar_avoid hs de
  have ax := P.collar_avoid hs ea
  have b₇ := (Ten.seven_edge uv au av).resolve_left off
  have e₇ := (Ten.seven_edge xu ax au).resolve_right off
  have d₀ := (Ten.zero_edge vw av aw).resolve_left (uv.1 0 a₀)
  apply nz
  rw [P.split6_sum hs surface R]
  exact Ten.opposite_zero (P.collar_clock hs ab).sparse (P.collar_clock hs bd).sparse
    (P.collar_clock hs de).sparse (P.collar_clock hs ea).sparse uv vw wx xu au av aw ax a₀ off
    (P.shared_gate hs ab go a₀ b₇) (P.shared_gate hs (P.collar_symm bd) go d₀ b₇)
    (P.shared_gate hs de go d₀ e₇) (P.shared_gate hs (P.collar_symm ea) go a₀ e₇)

theorem Setup.split6_divided (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.split6 fs i a b d e g h)
    (nz : P.net fs σ i ≠ 0) (a₀ : stamp (P.history σ a) 0) :
    P.divided σ a b d e := by
  obtain ⟨ab,bd,de,ea,_⟩ := P.split6_edges surface R
  have a₇ := P.split6_seven hs surface R nz a₀
  have uv := P.collar_pair hs ab
  have vw := P.collar_pair hs bd
  have wx := P.collar_pair hs de
  have xu := P.collar_pair hs ea
  have av := P.collar_avoid hs bd
  have aw := P.collar_avoid hs de
  obtain ⟨d₀,d₇⟩ := Ten.same_side_other uv vw av aw a₀ a₇
  rw [P.split6_sum hs surface R] at nz
  obtain ⟨mid,_⟩ := Ten.same_side_split
    (P.collar_clock hs ab).sparse (P.collar_clock hs bd).sparse
    (P.collar_clock hs de).sparse (P.collar_clock hs ea).sparse uv vw wx xu
    (P.collar_avoid hs ab) av aw (P.collar_avoid hs ea) a₀ a₇ nz
  have out (t : Time) (on : stamp (P.history σ a) t ∨ stamp (P.history σ d) t) :
      ¬ stamp (P.history σ b) t ∧ ¬ stamp (P.history σ e) t :=
    on.elim (fun m => ⟨uv.1 t m,(Ten.reverse_pair xu).1 t m⟩)
      (fun m => ⟨(Ten.reverse_pair vw).1 t m,wx.1 t m⟩)
  have n := out 3 (mid.imp And.left And.right)
  have g := out 4 (mid.imp And.right And.left).symm
  refine ⟨a₀,a₇,d₀,d₇,mid,⟨n.1,g.1⟩,⟨n.2,g.2⟩,?_⟩
  rw [P.linear_ring hs ab bd de ea a₀ a₇ (mid.imp And.left And.left)
    (mid.imp And.right And.right).symm] at nz
  intro eq
  simp [eq] at nz


theorem Setup.split6_blocked (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.split6 fs i a b d e g h)
    (div : P.divided σ a b d e) (corner : z = a ∨ z = b ∨ z = d ∨ z = e) :
    ¬ runHit G v x f (P.start σ) 3 z := by
  obtain ⟨ab,bd,de,ea,_⟩ := P.split6_edges surface R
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


end Xinghan.Joint
