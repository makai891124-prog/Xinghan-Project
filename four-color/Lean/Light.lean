import Paths
import Euler

/-!
# 最长路旋转与轻边

固定顶点 v。在其邻域的所有最长简单路中找一条起点弦，
弦后还须有起点的邻点。在这些弦中使被跨过的点数最少。
把弦前一段倒读，弦前的点成为新起点。
若新起点有第三个邻点，或者能缩短弦，或者出现可缩成 K₅ 的扇形。
-/

namespace Xinghan.Reduction

variable {V : Type} {G : Graph V} {v x : V} {s t : List V}

/-- 可直接由自然数强归纳选取最小见证，不调用搜索器。 -/
theorem leastValue {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  obtain ⟨n,h⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases p : ∃ m, m < n ∧ P m
    · obtain ⟨m,lt,hm⟩ := p
      exact ih m lt hm
    · exact ⟨n,h,fun m hm => Nat.le_of_not_lt fun lt => p ⟨m,lt,hm⟩⟩

structure InFan (G : Graph V) (v : V) (t : List V) : Prop where
  nd : t.Nodup
  spoke : ∀ z, z ∈ t → G.edge v z
  path : Trace G t

def Longest (G : Graph V) (v : V) (n : Nat) : Prop :=
  ∀ t, InFan G v t → t.length ≤ n

theorem InFan.bound (h : InFan G v t) (hs : Supports G s) : t.length ≤ s.length :=
  h.nd.length_le_of_subset (fun {_} hz => (hs.2 _ _ (h.spoke _ hz)).2)

theorem longest (hs : Supports G s) (e : G.edge v x) :
    ∃ y t, InFan G v (y :: t) ∧ Longest G v (y :: t).length := by
  have single : InFan G v [x] := by
    refine ⟨by simp, fun z h => by simpa [List.eq_of_mem_singleton h] using e, ?_⟩
    intro a b p q he
    have := congrArg List.length he
    simp at this
    omega
  let P := fun n => ∃ t, InFan G v t ∧ s.length - t.length = n
  obtain ⟨n,⟨t,ht,htn⟩,minn⟩ := leastValue (P := P) ⟨_,[x],single,rfl⟩
  have mx : Longest G v t.length := by
    intro r hr
    have := minn _ ⟨r,hr,rfl⟩
    have hb := hr.bound hs
    omega
  cases t with
  | nil => exact False.elim (Nat.not_succ_le_zero 0 (mx [x] single))
  | cons y t => exact ⟨y,t,ht,mx⟩

theorem endpoint {n : Nat} (mx : Longest G v n) (ht : InFan G v (x :: t))
    (len : (x :: t).length = n) {z : V} (vz : G.edge v z) (xz : G.edge x z) :
    z ∈ t := by
  apply Classical.byContradiction
  intro off
  have zx : z ≠ x := by rintro rfl; exact G.irr _ xz
  have h : InFan G v (z :: x :: t) := by
    refine ⟨List.nodup_cons.mpr ⟨by simp [zx,off],ht.nd⟩,?_,trace_prepend (G.symm xz) ht.path⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|h
    · exact vz
    · exact ht.spoke _ h
  have := mx _ h
  rw [List.length_cons, len] at this
  omega

/-- 假想 v 的每个邻点在邻域内还有表外邻点，表长至多二。 -/
def Wide (G : Graph V) (v : V) : Prop :=
  ∀ x, G.edge v x → ∀ l : List V, l.length ≤ 2 →
    ∃ z, G.edge v z ∧ G.edge x z ∧ z ∉ l

/-- p 非空，故 xu 确是一条弦。r 中还有另一位起点邻居。 -/
def Chord (G : Graph V) (v : V) (n k : Nat) : Prop :=
  ∃ (x u : V) (p r : List V), InFan G v (x :: (p ++ u :: r)) ∧
    (x :: (p ++ u :: r)).length = n ∧ p ≠ [] ∧ p.length = k ∧
    G.edge x u ∧ ∃ z ∈ r, G.edge x z

theorem has_chord (wide : Wide G v) (mx : Longest G v (x :: t).length)
    (ht : InFan G v (x :: t)) : ∃ k, Chord G v (x :: t).length k := by
  have vx := ht.spoke x (by simp)
  obtain ⟨z,vz,xz,_⟩ := wide x vx [] (by simp)
  have hz := endpoint mx ht rfl vz xz
  obtain ⟨w,t,rfl⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp (List.length_pos_of_mem hz))
  obtain ⟨a,va,xa,na⟩ := wide x vx [w] (by simp)
  have ha := endpoint mx ht rfl va xa
  obtain ⟨b,vb,xb,nb⟩ := wide x vx [w,a] (by simp)
  have hb := endpoint mx ht rfl vb xb
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ha hb na nb
  obtain ⟨p,r,rfl⟩ := List.append_of_mem (ha.resolve_left na)
  have m := hb.resolve_left nb.1
  rcases List.mem_append.mp m with bp|br
  · obtain ⟨l,j,rfl⟩ := List.append_of_mem bp
    refine ⟨_,x,b,w :: l,j ++ a :: r,?_,?_,by simp,rfl,xb,a,by simp,xa⟩
    · simpa using ht
    · simp [Nat.add_assoc]
  · exact ⟨_,x,a,w :: p,r,ht,rfl,by simp,rfl,xa,b,
      (List.mem_cons.mp br).resolve_left nb.2,xb⟩

/-- 缩扇形只需这条独立的组合引理，最终由 Fan.lean 提供。 -/
def ExcludeFan (G : Graph V) : Prop :=
  ∀ (v x y u : V) (l r : List V), InFan G v (x :: (l ++ y :: u :: r)) →
    G.edge x u → (∃ z ∈ r, G.edge x z) → (∃ z ∈ r, G.edge y z) → False

theorem not_wide (hs : Supports G s) (e : G.edge v x) (nofan : ExcludeFan G) :
    ¬ Wide G v := by
  intro wide
  obtain ⟨a,t,ht,mx⟩ := longest hs e
  obtain ⟨k,⟨x,u,p,r,h,len,ne,pk,xu,xr⟩,mn⟩ := leastValue (has_chord wide mx ht)
  obtain ⟨l,y,hl⟩ := (List.eq_nil_or_concat p).resolve_left ne
  rw [List.concat_eq_append] at hl
  subst p
  simp only [List.append_assoc,List.singleton_append] at h len
  have yu : G.edge y u := h.path y u (x :: l) r rfl
  have rot : InFan G v (y :: (l.reverse ++ x :: u :: r)) := by
    have ho : InFan G v ((l ++ [y]).reverse ++ x :: u :: r) := by
      have h' : InFan G v (x :: ((l ++ [y]) ++ u :: r)) := by simpa using h
      exact ⟨nd_rotate h'.nd, fun _ hz => h'.spoke _ (mem_rotate.mp hz),trace_rotate h'.path xu⟩
    simpa using ho
  have vy := rot.spoke y (by simp)
  obtain ⟨w,q,hw⟩ := List.exists_cons_of_ne_nil (show l.reverse ++ [x] ≠ [] by simp)
  rw [List.append_cons l.reverse x,hw] at rot
  have qlen := congrArg List.length hw
  simp only [List.length_append,List.length_reverse,List.length_cons,List.length_nil] at qlen len pk
  obtain ⟨b,vb,yb,nb⟩ := wide y vy [w,u] (by simp)
  have hb := endpoint mx rot (by simp only [List.length_cons,List.length_append]; omega) vb yb
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at nb
  rcases List.mem_append.mp ((List.mem_cons.mp hb).resolve_left nb.1) with bq|br
  · obtain ⟨i,j,rfl⟩ := List.append_of_mem bq
    have less := mn (w :: i).length (by
      refine ⟨y,b,w :: i,j ++ u :: r,?_,?_,by simp,rfl,yb,u,by simp,yu⟩
      · simpa using rot
      · simp only [List.length_cons,List.length_append] at qlen ⊢
        omega)
    simp only [List.length_cons,List.length_append] at qlen less
    omega
  · exact nofan v x y u l r h xu xr ⟨b,(List.mem_cons.mp br).resolve_left nb.2,yb⟩

theorem light_of_no_fan (hs : Supports G s) (fa : ExcludeFan G)
    (has : ∃ x y, G.edge x y) :
    ∃ x y, G.edge x y ∧ ∃ t : List V, t.Nodup ∧
      (∀ z, z ∈ t ↔ G.edge x z ∧ G.edge y z) ∧ t.length ≤ 2 := by
  classical
  obtain ⟨v,x,e⟩ := has
  apply Classical.byContradiction
  intro strong
  apply not_wide hs e fa
  intro y vy l le
  apply Classical.byContradiction
  intro all
  let t := Euler.neighbors (fun a z => G.edge a z ∧ G.edge y z) s v
  have ch : ∀ z, z ∈ t ↔ G.edge v z ∧ G.edge y z := by
    intro z
    exact Euler.mem_neighbors.trans ⟨And.right,fun a => ⟨(hs.2 _ _ a.1).2,a⟩⟩
  have sub : t ⊆ l := by
    intro z hz
    obtain ⟨vz,yz⟩ := (ch z).mp hz
    exact Classical.byContradiction fun nz => all ⟨z,vz,yz,nz⟩
  have nd : t.Nodup := Euler.neighbors_nodup hs.1 v
  exact strong ⟨v,y,vy,t,nd,ch,Nat.le_trans (nd.length_le_of_subset sub) le⟩

end Xinghan.Reduction
