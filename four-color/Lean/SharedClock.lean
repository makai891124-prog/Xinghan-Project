import CoherentFour

/-!
# 0、7 同侧的 AD 四角环

以同时含 0、7 的顶点为起点。若环和非零，它与对角顶点的 D 读数必分别
含有 3、4 或相反。另两角在时刻 4 是否被根分量命中也必须不同。
-/

namespace Xinghan.Ten

open Classical
open Xinghan.TenLocal (norm center weight)
variable {U V W X : Stamp}

def endsOnly (U : Stamp) := ∀ i : Time, U i ↔ i = 0 ∨ i = 7
def middle (U : Stamp) (m : Time) := ∀ i : Time, U i ↔ i = 0 ∨ i = m ∨ i = 7

theorem same_side_form (hu : Sparse U) (au : Avoid U) (u0 : U 0) (u7 : U 7) :
    endsOnly U ∨ middle U 3 ∨ middle U 4 := by
  have possibilities (i) (h : U i) : i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 7 := by
    have off (j) (no : ¬ U j) : i.val ≠ j.val := fun a => no (Fin.ext a ▸ h)
    have a := off 1 (hu 0 u0).1
    have b := off 2 (hu 0 u0).2
    have c := off 5 (fun m => (hu 5 m).2 u7)
    have d := off 6 (fun m => (hu 6 m).1 u7)
    have e := off 8 au.1
    have f := off 9 au.2
    simp only [Fin.ext_iff]
    omega
  by_cases a : U 3
  · have b : ¬ U 4 := (hu 3 a).1
    exact Or.inr (Or.inl (fun i => ⟨fun k => by
      rcases possibilities i k with e|e|e|e
      · exact .inl e
      · exact .inr (.inl e)
      · exact (b (e ▸ k)).elim
      · exact .inr (.inr e),by rintro (rfl|rfl|rfl) <;> assumption⟩))
  by_cases b : U 4
  · exact Or.inr (Or.inr (fun i => ⟨fun k => by
      rcases possibilities i k with e|e|e|e
      · exact .inl e
      · exact (a (e ▸ k)).elim
      · exact .inr (.inl e)
      · exact .inr (.inr e),by rintro (rfl|rfl|rfl) <;> assumption⟩))
  left
  intro i
  constructor
  · intro k
    rcases possibilities i k with e|e|e|e
    · exact .inl e
    · exact (a (e ▸ k)).elim
    · exact (b (e ▸ k)).elim
    · exact .inr e
  · rintro (rfl|rfl) <;> assumption

theorem height_two {a b : Time} (ne : a ≠ b) (h : ∀ i, U i ↔ i = a ∨ i = b) :
    height U = norm (3 * (a.val + (b.val : Int))) := by
  rw [height,size,mass_two _ ne h,mass_two _ ne h]
  rfl

theorem height_endpoints (hu : Sparse U) (au : Avoid U) (u0 : U 0) (u7 : U 7) :
    0 ≤ height U ∧ height U ≤ 2 := by
  rcases same_side_form hu au u0 u7 with h|h|h
  · rw [height_two (a := 0) (b := 7) (by decide) h]
    decide
  · have m := fun f => mass_three f (a := 0) (b := 3) (d := 7)
      (by decide) (by decide) (by decide) h
    rw [height,size,m,m]
    decide
  · have m := fun f => mass_three f (a := 0) (b := 4) (d := 7)
      (by decide) (by decide) (by decide) h
    rw [height,size,m,m]
    decide

theorem edge_endpoints (u0 : U 0) (u7 : U 7) (V : Stamp) :
    winding U V = norm (height V - height U) := by
  have short : ¬ Long U := fun h => h.excludes_seven u0 u7
  simp [winding,weight,short]

theorem sparse_apart (hv : Sparse V) {i j : Time} (hi : V i) (hj : V j)
    (lt : i.val < j.val) : i.val+3 ≤ j.val := by
  have a : i+1 ≠ j := fun k => (hv i hi).1 (k.symm ▸ hj)
  have b : i+2 ≠ j := fun k => (hv i hi).2 (k.symm ▸ hj)
  simp only [ne_eq,Fin.ext_iff,Fin.val_add] at a b
  omega

theorem two_bands (hv : Sparse V) (av : Avoid V) (v0 : ¬ V 0) (v7 : ¬ V 7)
    {a b : Time} (va : V a) (vb : V b) (a₁ : 1 ≤ a.val) (a₃ : a.val ≤ 3)
    (b₄ : 4 ≤ b.val) (b₆ : b.val ≤ 6) : ∀ i : Time, V i ↔ i = a ∨ i = b := by
  intro i
  constructor
  · intro hi
    have off (j) (no : ¬ V j) : i.val ≠ j.val := fun a => no (Fin.ext a ▸ hi)
    have lo := off 0 v0
    have end7 := off 7 v7
    have end8 := off 8 av.1
    have end9 := off 9 av.2
    have p := sparse_apart hv hi va
    have q := sparse_apart hv va hi
    have r := sparse_apart hv hi vb
    have s := sparse_apart hv vb hi
    simp only [Fin.ext_iff]
    omega
  · rintro (rfl|rfl) <;> assumption

theorem neighbor_height (h : endsOnly U) (hv : Sparse V) (av : Avoid V) (uv : Pair U V) :
    0 ≤ height V ∧ height V ≤ 2 := by
  have v0 := uv.1 0 ((h _).mpr (.inl rfl))
  have v7 := uv.1 7 ((h _).mpr (.inr rfl))
  have off (j : Time) (lo : 1 ≤ j.val) (hi : j.val ≤ 6) : ¬ U j := by
    rw [h]
    simp only [Fin.ext_iff]
    omega
  have low : V 1 ∨ V 2 ∨ V 3 :=
    (uv.2 1).resolve_left (by unfold recent; rw [h,h,h]; decide)
  have high : V 4 ∨ V 5 ∨ V 6 :=
    (uv.2 4).resolve_left (by unfold recent; rw [h,h,h]; decide)
  have left : ∃ a : Time, V a ∧ 1 ≤ a.val ∧ a.val ≤ 3 := by
    rcases low with k|k|k
    · exact ⟨1,k,by decide⟩
    · exact ⟨2,k,by decide⟩
    · exact ⟨3,k,by decide⟩
  have right : ∃ b : Time, V b ∧ 4 ≤ b.val ∧ b.val ≤ 6 := by
    rcases high with k|k|k
    · exact ⟨4,k,by decide⟩
    · exact ⟨5,k,by decide⟩
    · exact ⟨6,k,by decide⟩
  obtain ⟨a,va,a₁,a₃⟩ := left
  obtain ⟨b,vb,b₄,b₆⟩ := right
  have exactV := two_bands hv av v0 v7 va vb a₁ a₃ b₄ b₆
  have short : ¬ recent U (a+1) := by
    unfold recent
    refine not_or.mpr ⟨off _ ?_ ?_,not_or.mpr ⟨off _ ?_ ?_,off _ ?_ ?_⟩⟩ <;>
      simp only [Fin.val_add] <;> omega
  have cover := (uv.2 (a+1)).resolve_left short
  have gap := sparse_apart hv va vb (by omega)
  simp only [recent,exactV,Fin.ext_iff,Fin.val_add] at cover
  have small : b.val ≤ a.val+3 := by omega
  have eq : b.val = a.val+3 := by omega
  rw [height_two (a := a) (b := b) (fun e => by rw [e] at gap; omega) exactV]
  unfold norm
  have res : (3 * ((a.val : Int) + b.val) + 2) % 5 = a.val + 1 := by omega
  omega

theorem same_side_other (uv : Pair U V) (vw : Pair V W)
    (av : Avoid V) (aw : Avoid W) (u0 : U 0) (u7 : U 7) : W 0 ∧ W 7 :=
  ⟨(zero_edge vw av aw).resolve_left (uv.1 0 u0),
   (seven_edge vw av aw).resolve_left (uv.1 7 u7)⟩

theorem same_side_end (hu : Sparse U) (hv : Sparse V) (hw : Sparse W) (hx : Sparse X)
    (uv : Pair U V) (vw : Pair V W) (wx : Pair W X) (xu : Pair X U)
    (au : Avoid U) (av : Avoid V) (aw : Avoid W) (ax : Avoid X) (u0 : U 0) (u7 : U 7)
    (endpt : endsOnly U ∨ endsOnly W) :
    winding U V + winding V W + winding W X + winding X U = 0 := by
  obtain ⟨w0,w7⟩ := same_side_other uv vw av aw u0 u7
  have low := height_endpoints hu au u0 u7
  have high := height_endpoints hw aw w0 w7
  have mv : 0 ≤ height V ∧ height V ≤ 2 := endpt.elim
    (fun h => neighbor_height h hv av uv) (fun h => neighbor_height h hv av (reverse_pair vw))
  have mx : 0 ≤ height X ∧ height X ≤ 2 := endpt.elim
    (fun h => neighbor_height h hx ax (reverse_pair xu)) (fun h => neighbor_height h hx ax wx)
  rw [winding_reverse V W,winding_reverse X U,edge_endpoints u0 u7,edge_endpoints u0 u7,
    edge_endpoints w0 w7,edge_endpoints w0 w7]
  unfold norm
  omega

theorem middle_diff (h : middle U 3) (k : middle W 4)
    (hv : Sparse V) (av : Avoid V) (uv : Pair U V) (vw : Pair V W) :
    winding U V + winding V W = (if (V 2 ↔ V 5) then 2 else -3) := by
  have u0 := (h 0).mpr (.inl rfl)
  have u7 := (h 7).mpr (.inr (.inr rfl))
  have w0 := (k 0).mpr (.inl rfl)
  have w7 := (k 7).mpr (.inr (.inr rfl))
  have v3 := uv.1 3 ((h 3).mpr (.inr (.inl rfl)))
  have v4 := (reverse_pair vw).1 4 ((k 4).mpr (.inr (.inl rfl)))
  have v0 := uv.1 0 u0
  have v7 := uv.1 7 u7
  have lo : V 1 ∨ V 2 ∨ V 3 := ((reverse_pair vw).2 1).resolve_left
    (by unfold recent; rw [k,k,k]; decide)
  have hi : V 4 ∨ V 5 ∨ V 6 := (uv.2 4).resolve_left
    (by unfold recent; rw [h,h,h]; decide)
  have one : V 1 ∨ V 2 := Or.imp_right (fun e => e.resolve_right v3) lo
  have two := hi.resolve_left v4
  have bound1 : ∃ a : Time, V a ∧ 1 ≤ a.val ∧ a.val ≤ 2 := by
    rcases one with j|j
    · exact ⟨1,j,by decide⟩
    · exact ⟨2,j,by decide⟩
  have bound2 : ∃ b : Time, V b ∧ 5 ≤ b.val ∧ b.val ≤ 6 := by
    rcases two with j|j
    · exact ⟨5,j,by decide⟩
    · exact ⟨6,j,by decide⟩
  obtain ⟨a,va,a₁,a₂⟩ := bound1
  obtain ⟨b,vb,b₅,b₆⟩ := bound2
  have ev := two_bands hv av v0 v7 va vb a₁ (by omega) (by omega) b₆
  have u : height U = 0 := by
    have m := fun f => mass_three f (a := 0) (b := 3) (d := 7)
      (by decide) (by decide) (by decide) h
    rw [height,size,m,m]
    decide
  have w : height W = 2 := by
    have m := fun f => mass_three f (a := 0) (b := 4) (d := 7)
      (by decide) (by decide) (by decide) k
    rw [height,size,m,m]
    decide
  have ne : a ≠ b := fun eq => by rw [eq] at a₂; omega
  rw [winding_reverse V W,edge_endpoints u0 u7,edge_endpoints w0 w7,u,w,height_two ne ev]
  have e₂ := ev 2
  have e₅ := ev 5
  simp only [Fin.ext_iff] at e₂ e₅
  have t₂ : V 2 ↔ a.val = 2 := by rw [e₂]; omega
  have t₅ : V 5 ↔ b.val = 5 := by rw [e₅]; omega
  simp only [t₂,t₅,norm]
  split <;> omega

theorem same_side_split (hu : Sparse U) (hv : Sparse V) (hw : Sparse W) (hx : Sparse X)
    (uv : Pair U V) (vw : Pair V W) (wx : Pair W X) (xu : Pair X U)
    (au : Avoid U) (av : Avoid V) (aw : Avoid W) (ax : Avoid X) (u0 : U 0) (u7 : U 7)
    (ne : winding U V + winding V W + winding W X + winding X U ≠ 0) :
    ((U 3 ∧ W 4) ∨ (U 4 ∧ W 3)) ∧ ¬ ((V 2 ↔ V 5) ↔ (X 2 ↔ X 5)) := by
  obtain ⟨w0,w7⟩ := same_side_other uv vw av aw u0 u7
  have off : ¬ (endsOnly U ∨ endsOnly W) :=
    fun g => ne (same_side_end hu hv hw hx uv vw wx xu au av aw ax u0 u7 g)
  have distinct : U ≠ W := by
    rintro rfl
    apply ne
    have := winding_reverse U V
    have := winding_reverse U X
    omega
  have unique (m : Time) (a : middle U m) (b : middle W m) : False :=
    distinct (funext fun j => propext ((a j).trans (b j).symm))
  rcases (same_side_form hu au u0 u7).resolve_left (not_or.mp off).1 with h|h <;>
    rcases (same_side_form hw aw w0 w7).resolve_left (not_or.mp off).2 with k|k
  · exact (unique 3 h k).elim
  · refine ⟨Or.inl ⟨(h 3).mpr (.inr (.inl rfl)),(k 4).mpr (.inr (.inl rfl))⟩,?_⟩
    intro same
    have v := middle_diff h k hv av uv vw
    have x := middle_diff h k hx ax (reverse_pair xu) (reverse_pair wx)
    simp only [same] at v
    apply ne
    rw [winding_reverse W X,winding_reverse X U]
    omega
  · refine ⟨Or.inr ⟨(h 4).mpr (.inr (.inl rfl)),(k 3).mpr (.inr (.inl rfl))⟩,?_⟩
    intro same
    have v := middle_diff k h hv av (reverse_pair vw) (reverse_pair uv)
    have x := middle_diff k h hx ax wx xu
    simp only [same] at v
    apply ne
    rw [winding_reverse U V,winding_reverse V W]
    omega
  · exact (unique 4 h k).elim

/-- 只看时刻集的稀疏、相邻和避开约束，0、7 同侧仍可有非零环和。
    这个四元组没有给出内部邻点或实际换色轨迹。 -/
theorem same_side_example :
    ∃ U V W X : Stamp, Sparse U ∧ Sparse V ∧ Sparse W ∧ Sparse X ∧
      Pair U V ∧ Pair V W ∧ Pair W X ∧ Pair X U ∧
      Avoid U ∧ Avoid V ∧ Avoid W ∧ Avoid X ∧ U 0 ∧ U 7 ∧
      winding U V + winding V W + winding W X + winding X U = -5 := by
  let U : Stamp := fun i => i = 0 ∨ i = 3 ∨ i = 7
  let V : Stamp := fun i => i = 1 ∨ i = 5
  let W : Stamp := fun i => i = 0 ∨ i = 4 ∨ i = 7
  let X : Stamp := fun i => i = 2 ∨ i = 5
  have facts : Sparse U ∧ Sparse V ∧ Sparse W ∧ Sparse X ∧
      Pair U V ∧ Pair V W ∧ Pair W X ∧ Pair X U ∧
      Avoid U ∧ Avoid V ∧ Avoid W ∧ Avoid X ∧ U 0 ∧ U 7 := by
    unfold Sparse Pair recent Avoid U V W X
    simp only [Fin.ext_iff,Fin.val_add]
    repeat' apply And.intro
    all_goals intros; repeat' apply And.intro
    all_goals first | omega | decide
  obtain ⟨hu,hv,hw,hx,uv,vw,wx,xu,au,av,aw,ax,u0,u7⟩ := facts
  refine ⟨U,V,W,X,hu,hv,hw,hx,uv,vw,wx,xu,au,av,aw,ax,u0,u7,?_⟩
  have a : middle U 3 := fun _ => Iff.rfl
  have b : middle W 4 := fun _ => Iff.rfl
  have p := middle_diff a b hv av uv vw
  have q := middle_diff a b hx ax (reverse_pair xu) (reverse_pair wx)
  rw [ite_eq_right (show ¬ (V 2 ↔ V 5) by unfold V; decide)] at p
  rw [ite_eq_left (show X 2 ↔ X 5 by unfold X; decide)] at q
  rw [winding_reverse W X,winding_reverse X U]
  omega

end Xinghan.Ten
