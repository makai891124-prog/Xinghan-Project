import FifteenDual

/-!
真实图的核对。盘内成对的有向边、五条外缘、五条新辐条恰好各给出一对端口。
三角面表是从上轮的平面场景取来的，没有把网的合法着色塞进几何条件。
-/

namespace Xinghan.Marked

open Classical
open Xinghan.Reduction
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Joint
open Xinghan.Joint.Eliminate (validFaces)

variable {E F V : Type} {G : Graph V} {v x y u : V} {Y : Seat → V} {s : List V}
  {fs : List (Face V)} {A B : List (Edge V)}

def Paired (net : List (Star E)) :=
  ∃ l : List E, l.Nodup ∧ (edges net).Perm (l ++ l)

def NoLoop (net : List (Star E)) :=
  ∀ t ∈ net, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1

def EvenAt (net : List (Star E)) (p : E → Bool) :=
  ∀ t ∈ net, xor (xor (p t.1) (p t.2.1)) (p t.2.2) = false

/-- Every edge lies in some subgraph of even degree. -/
def NoBridge (net : List (Star E)) := ∀ e ∈ edges net, ∃ p, EvenAt net p ∧ p e = true

theorem nd_image (l : List E) (f : E → F) (h : l.Nodup)
    (t : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro r
      obtain ⟨y,hy,e⟩ := List.mem_map.mp r
      have eq := t y (List.mem_cons_of_mem _ hy) x List.mem_cons_self e
      exact hn (eq ▸ hy)
    exact ih ht (fun a ha b hb => t a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

noncomputable def canon (s : List V) (e : Edge V) : Edge V := key s e.1 e.2

theorem canon_eq (s : List V) {i j : Edge V} (h : canon s i = canon s j) :
    i = j ∨ i = j.swap := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  simp only [canon,key] at h
  split at h <;> split at h <;> cases h <;> simp

theorem dual_edges (s : List V) (fs : List (Face V)) :
    edges (dual s fs) = (fs.flatMap sides).map (canon s) := by
  induction fs with
  | nil => rfl
  | cons t fs ih =>
    rw [List.flatMap_cons,List.map_append,← ih]
    rfl

theorem no_loop_dual (s : List V) (r : validFaces G fs) : NoLoop (dual s fs) := by
  have aux (i j k : V) (a : G.edge i j) (b : G.edge k i) :
      key s i j ≠ key s j k := by
    intro h
    rcases canon_eq s (i := (i,j)) (j := (j,k)) h with t|t
    · have e : i = j := congrArg Prod.fst t
      exact G.irr _ (e ▸ a)
    have e : i = k := congrArg Prod.fst t
    exact G.irr _ (e ▸ b)
  intro t ht
  obtain ⟨⟨a,b,c⟩,h,rfl⟩ := List.mem_map.mp ht
  obtain ⟨i,j,k⟩ := r _ h
  exact ⟨aux a b c i k,aux b c a j i,aux c a b k j⟩

theorem half_unique (m : Completion.scene G s v Y fs)
    (d : (fs.flatMap sides).Perm (border Y ++ A ++ A.map Prod.swap)) :
    ((border Y ++ A).map (canon s)).Nodup := by
  obtain ⟨nd,_,off⟩ := List.nodup_append.mp
    (d.nodup_iff.mp (SmallControl.sides_once m.wheel m.shortest))
  apply nd_image _ _ nd
  intro i hi j hj eq
  rcases canon_eq s eq with h|h
  · exact h
  subst i
  exfalso
  rcases List.mem_append.mp hj with b|a
  · rcases List.mem_append.mp hi with c|a
    · exact Surgery.rim_clean m.wheel _ _ b c
    exact off _ hj _ (List.mem_map.mpr ⟨_,a,Prod.swap_swap j⟩) rfl
  exact off _ hi _ (List.mem_map.mpr ⟨_,a,rfl⟩) rfl

def spokes (v : V) (Y : Seat → V) : List (Edge V) :=
  [(v,Y .p),(v,Y .q),(v,Y .r),(v,Y .s),(v,Y .t)]

theorem spokes_unique (w : Fixed.Wheel G v Y) (s : List V) :
    ((spokes v Y).map (canon s)).Nodup := by
  let l := [Y .p,Y .q,Y .r,Y .s,Y .t]
  have eq : spokes v Y = l.map (fun x => (v,x)) := rfl
  rw [eq,List.map_map]
  apply nd_image _ _ w.rim.1
  intro x _ y _ h
  rcases canon_eq s (i := (v,x)) (j := (v,y)) h with e|e
  · exact congrArg Prod.snd e
  exact (show x = v from congrArg Prod.snd e).trans (congrArg Prod.fst e)

theorem halves_unique (m : Completion.scene G s v Y fs)
    (d : (fs.flatMap sides).Perm (border Y ++ A ++ A.map Prod.swap)) :
    ((spokes v Y).map (canon s) ++ (border Y ++ A).map (canon s)).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨spokes_unique m.wheel _,half_unique m d,?_⟩
  intro i hi j hj eq
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  obtain ⟨⟨x,y⟩,hb,rfl⟩ := List.mem_map.mp hj
  have t : a.1 = v := by simp [spokes] at ha; grind
  have e := (Eliminate.validFaces.pivot m.shortest.1.1 (d.mem_iff.mpr
    (List.mem_append_left _ hb)))
  obtain ⟨_,k,_⟩ := e
  rcases canon_eq s eq with h|h
  · exact k.2.1 ((congrArg Prod.fst h.symm).trans t)
  exact k.2.2 ((congrArg Prod.fst h.symm).trans t)

theorem petals_pair (v : V) (Y : Seat → V) :
    ((seats.map (petal v Y)).flatMap sides).Perm
      (spokes v Y ++ (spokes v Y).map Prod.swap ++ (border Y).map Prod.swap) := by
  apply List.perm_iff_count.mpr
  intro a
  simp only [seats,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
    sides,petal,Shadow.next,spokes,border,Prod.swap_prod_mk,List.count_append,
    List.count_cons,List.count_nil]
  ac_rfl

theorem canon_flip (p : Supports G s) (h : ∀ e ∈ A, G.edge e.1 e.2) :
    (A.map Prod.swap).map (canon s) = A.map (canon s) := by
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨x,y⟩ m
  exact key_symm p (G.symm (h _ m))

theorem web_paired (m : Completion.scene G s v Y fs) : Paired (web s v Y fs) := by
  obtain ⟨A,d⟩ := m.shortest.1.2
  have core : ∀ e ∈ border Y ++ A, G.edge e.1 e.2 := by
    rintro ⟨x,y⟩ h
    obtain ⟨_,k,_⟩ := Eliminate.validFaces.pivot m.shortest.1.1
      (d.mem_iff.mpr (List.mem_append_left _ h))
    exact k.1
  have w : ∀ e ∈ spokes v Y, G.edge e.1 e.2 := by
    intro e h
    simp only [spokes,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> exact m.wheel.spoke _
  refine ⟨_,halves_unique m d,?_⟩
  rw [web,dual_edges,sealedFaces,List.flatMap_append]
  apply ((petals_pair v Y).append d |>.map (canon s)).trans
  simp only [List.map_append,canon_flip m.supp w,
    canon_flip (A := border Y) m.supp (fun e h => core e (List.mem_append_left _ h)),
    canon_flip (A := A) m.supp (fun e h => core e (List.mem_append_right _ h))]
  apply List.perm_iff_count.mpr
  intro a
  simp only [List.count_append]
  omega

noncomputable def along (x : V) (e : Edge V) : Bool := xor (decide (e.1 = x)) (decide (e.2 = x))

theorem along_key (s : List V) (x a b : V) :
    along x (key s a b) = xor (decide (a = x)) (decide (b = x)) := by
  rw [key]
  split
  · rfl
  exact Bool.xor_comm _ _

theorem around_vertex (s : List V) (x : V) (fs : List (Face V)) :
    EvenAt (dual s fs) (along x) := by
  intro t ht
  obtain ⟨⟨a,b,c⟩,_,rfl⟩ := List.mem_map.mp ht
  simp only [dualStar,along_key]
  cases decide (a = x) <;> cases decide (b = x) <;> cases decide (c = x) <;> rfl

theorem dual_bridgeless (s : List V) (h : validFaces G fs) : NoBridge (dual s fs) := by
  intro e m
  rw [dual_edges] at m
  obtain ⟨⟨x,y⟩,t,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,k,_⟩ := h.pivot t
  have n : y ≠ x := fun q => G.irr _ (q ▸ k)
  refine ⟨_,around_vertex s x fs,?_⟩
  simp [canon,along_key,n]

theorem web_checks (m : Completion.scene G s v Y fs) :
    Paired (web s v Y fs) ∧ NoLoop (web s v Y fs) ∧ NoBridge (web s v Y fs) :=
  ⟨web_paired m,no_loop_dual s (seal_real m),dual_bridgeless s (seal_real m)⟩

end Xinghan.Marked
