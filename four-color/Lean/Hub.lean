import Double
import Bridge
import Cross

/-!
# 把指定五轮的干扰证据带回原图

这里确实要求邻点按给定次序有五条圈边。删点后给定的着色只须满足
c p = c r。其余四个色位是否互异，从原图不可着色推出。
-/

namespace Xinghan.Reduction

open Xinghan.Boundary (Color Proper Colorable)

variable {V : Type} {G : Graph V} {v p q r s t : V}
  {c : V → Color} {l : List V}

/-- 新中心 none 可以直接还原为原轮心 v。 -/
theorem color_of_fill {N : V → Prop} (cover : ∀ x, G.edge v x → N x)
    (fill : Kempe.Fillable (cut G v).edge N) : Colorable G.edge := by
  obtain ⟨d,hd⟩ := fill
  refine restore (G := G) (v := v) (c := fun x => d (some x)) (k := d none) ?_ ?_
  · exact fun x y e => hd (x := some x) (y := some y) e
  · exact fun x e => hd (x := some x) (y := none) (cover x e)

/-- 不可着色时，除了 r 重复 p，余下四个位置不能再有同色对。 -/
theorem four_positions (bad : ¬ Colorable G.edge) (rim : Rim G v [p,q,r,s,t])
    (hc : Proper (cut G v).edge c) (eq : c p = c r) :
    Kempe.Distinct c p q s t := by
  obtain ⟨⟨pq,pr,ps,pt⟩,⟨qr,qs,qt⟩,⟨rs,rt⟩,st⟩ :
      (p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ p ≠ t) ∧ (q ≠ r ∧ q ≠ s ∧ q ≠ t) ∧
        (r ≠ s ∧ r ≠ t) ∧ s ≠ t := by simpa [List.nodup_cons] using rim.1
  have vp := (rim.2 p).mp (by simp)
  have vq := (rim.2 q).mp (by simp)
  have vr := (rim.2 r).mp (by simp)
  have vs := (rim.2 s).mp (by simp)
  have vt := (rim.2 t).mp (by simp)
  have unique {i j : V} (vi : G.edge v i) (vj : G.edge v j)
      (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r) : c i ≠ c j := by
    intro same
    exact bad ((double_iff rim rfl).mp
      ⟨c,r,p,i,j,hc,vr,vp,vi,vj,pr.symm,ij,ir,jr,eq.symm,same⟩)
  exact ⟨unique vp vq pq pr qr, unique vp vs ps pr rs.symm, unique vp vt pt pr rt.symm,
    unique vq vs qs qr rs.symm, unique vq vt qt qr rt.symm, unique vs vt st rs.symm rt.symm⟩

/-- 两条阻挡路共用 q。最后的 Clash 是一个有边相接的见证，
    该边两端分别在 p 的 AC 分量和 r 的 AD 分量内，旧色分别是 C、D。 -/
def HubBlocked (G : Graph V) (v p q r s t : V) (c : V → Color) : Prop :=
  Kempe.Distinct c p q s t ∧
  Kempe.Link (cut G v).edge c (c q) (c s) q s ∧
  Kempe.Link (cut G v).edge c (c q) (c t) q t ∧
  Kempe.Clash (cut G v).edge c p r s t

theorem colorable_or_hub (pl : Planar G) (rim : Rim G v [p,q,r,s,t])
    (pq : G.edge p q) (qr : G.edge q r) (rs : G.edge r s)
    (st : G.edge s t) (tp : G.edge t p)
    (hc : Proper (cut G v).edge c) (eq : c p = c r) :
    Colorable G.edge ∨ HubBlocked G v p q r s t c := by
  by_cases done : Colorable G.edge
  · exact .inl done
  have hd := four_positions done rim hc eq
  obtain ⟨⟨_,pr,ps,_⟩,⟨_,qs,qt⟩,⟨_,rt⟩,_⟩ :
      (p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ p ≠ t) ∧ (q ≠ r ∧ q ≠ s ∧ q ≠ t) ∧
        (r ≠ s ∧ r ≠ t) ∧ s ≠ t := by simpa [List.nodup_cons] using rim.1
  have vp := (rim.2 p).mp (by simp)
  have vq := (rim.2 q).mp (by simp)
  have vr := (rim.2 r).mp (by simp)
  have vs := (rim.2 s).mp (by simp)
  have vt := (rim.2 t).mp (by simp)
  obtain ⟨nc₁,nc₂⟩ := five_noncrossing_both pl vp vq vr vs vt
    pq qr rs st tp pr ps qs qt rt
  have off {i : V} (vi : G.edge v i) : i ≠ v := by rintro rfl; exact G.irr _ vi
  have cycle : Kempe.Rim (cut G v).edge p q r s t :=
    ⟨.inl ⟨pq,off vp,off vq⟩, .inl ⟨qr,off vq,off vr⟩, .inl ⟨rs,off vr,off vs⟩,
     .inl ⟨st,off vs,off vt⟩, .inl ⟨tp,off vt,off vp⟩⟩
  have kc : Kempe.Proper (cut G v).edge c := fun {i j} e => hc i j e
  rcases Kempe.five_or_clash kc cycle hd eq.symm nc₁ nc₂ with fill | jam
  · left
    apply color_of_fill _ fill
    intro x e
    have h := (rim.2 x).mpr e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [Kempe.FiveN, Kempe.FourN]
  · exact .inr ⟨hd,jam⟩

theorem Critical.hub_blocked (h : Critical G l) (pl : Planar G)
    (rim : Rim G v [p,q,r,s,t])
    (pq : G.edge p q) (qr : G.edge q r) (rs : G.edge r s)
    (st : G.edge s t) (tp : G.edge t p)
    (hc : Proper (cut G v).edge c) (eq : c p = c r) :
    HubBlocked G v p q r s t c :=
  (colorable_or_hub pl rim pq qr rs st tp hc eq).resolve_left h.bad

def HubWitness (G : Graph V) (v p q r s t : V) : Prop :=
  ∃ c, Proper (cut G v).edge c ∧ c p = c r ∧ HubBlocked G v p q r s t c

theorem Critical.hub_witness (h : Critical G l) (pl : Planar G)
    (rim : Rim G v [p,q,r,s,t])
    (pq : G.edge p q) (qr : G.edge q r) (rs : G.edge r s)
    (st : G.edge s t) (tp : G.edge t p)
    (gap : ¬ G.edge p r) : HubWitness G v p q r s t := by
  have pr : p ≠ r := by
    intro e
    exact (List.nodup_cons.mp rim.1).1 (by simp [e])
  obtain ⟨c,hc,eq⟩ := h.singles v p r ((rim.2 p).mp (by simp)) ((rim.2 r).mp (by simp)) pr gap
  exact ⟨c,hc,eq,h.hub_blocked pl rim pq qr rs st tp hc eq⟩

/-- 以一条真实边作为一条对角走法，另一条对角走法就不能避开这条边的两端。 -/
theorem edge_blocks_across (nc : Kempe.Noncrossing (cut G v).edge r s p q)
    (vp : G.edge v p) (vr : G.edge v r) (pr : G.edge p r)
    {B : V → Prop} (np : ¬ B p) (nr : ¬ B r)
    (walk : Kempe.Walk (cut G v).edge B s q) : False := by
  have rv : r ≠ v := by rintro rfl; exact G.irr _ vr
  have pv : p ≠ v := by rintro rfl; exact G.irr _ vp
  have single : Kempe.Walk (cut G v).edge (fun i => i = p ∨ i = r) r p :=
    (Kempe.Walk.start (.inr rfl)).step (.inl ⟨G.symm pr,rv,pv⟩) (.inl rfl)
  apply nc
  refine ⟨_, _, single, walk, ?_⟩
  rintro i (rfl | rfl)
  · exact np
  · exact nr

theorem consecutive_chord_gap (pl : Planar G) (rim : Rim G v [p,q,r,s,t])
    (pq : G.edge p q) (qr : G.edge q r) (rs : G.edge r s)
    (st : G.edge s t) (tp : G.edge t p) :
    (¬ G.edge p r) ∨ (¬ G.edge q s) := by
  obtain ⟨⟨npq,pr,ps,_⟩,⟨nqr,qs,qt⟩,⟨nrs,rt⟩,_⟩ :
      (p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ p ≠ t) ∧ (q ≠ r ∧ q ≠ s ∧ q ≠ t) ∧
        (r ≠ s ∧ r ≠ t) ∧ s ≠ t := by simpa [List.nodup_cons] using rim.1
  have vp := (rim.2 p).mp (by simp)
  have vq := (rim.2 q).mp (by simp)
  have vr := (rim.2 r).mp (by simp)
  have vs := (rim.2 s).mp (by simp)
  have vt := (rim.2 t).mp (by simp)
  have nc := five_noncrossing pl vr vs vt vp vq rs st tp pq qr
    rt pr.symm ps.symm qs.symm qt.symm
  by_cases a : G.edge p r
  · right
    intro b
    have sv : s ≠ v := by rintro rfl; exact G.irr _ vs
    have qv : q ≠ v := by rintro rfl; exact G.irr _ vq
    have second : Kempe.Walk (cut G v).edge (fun i => i = q ∨ i = s) s q :=
      (Kempe.Walk.start (.inr rfl)).step (.inl ⟨G.symm b,sv,qv⟩) (.inl rfl)
    exact edge_blocks_across nc vp vr a (fun h => h.elim npq ps)
      (fun h => h.elim nqr.symm nrs) second
  · exact .inl a

theorem turn_five_rim (rim : Rim G v [p,q,r,s,t]) : Rim G v [q,r,s,t,p] := by
  constructor
  · have h := rim.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true, not_or] at h ⊢
    obtain ⟨⟨pq,pr,ps,pt⟩,⟨qr,qs,qt⟩,⟨rs,rt⟩,st⟩ := h
    exact ⟨⟨qr,qs,qt,Ne.symm pq⟩,⟨rs,rt,Ne.symm pr⟩,⟨st,Ne.symm ps⟩,Ne.symm pt⟩
  · intro i
    rw [← rim.2]
    simp only [List.mem_cons, List.not_mem_nil, or_left_comm, or_comm]

/-- 不必预先指定非边或给定删点着色。按两种相邻起点之一读边界，就能取得证据。 -/
theorem Critical.hub_either (h : Critical G l) (pl : Planar G)
    (rim : Rim G v [p,q,r,s,t])
    (pq : G.edge p q) (qr : G.edge q r) (rs : G.edge r s)
    (st : G.edge s t) (tp : G.edge t p) :
    HubWitness G v p q r s t ∨ HubWitness G v q r s t p := by
  rcases consecutive_chord_gap pl rim pq qr rs st tp with a | b
  · exact .inl (h.hub_witness pl rim pq qr rs st tp a)
  · exact .inr (h.hub_witness pl (turn_five_rim rim) qr rs st tp pq b)

end Xinghan.Reduction
