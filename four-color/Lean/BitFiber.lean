import SwitchSieve

/-!
# 固定边界的精确分层

第一位把顶点分为两组。保留同组边。沿保留边，第二位必须交替。
每个接触固定点的连通分量没有自由位，其他每个分量贡献一位。
下文不要求图平面、简单或连通。pin 还可以固定支撑外的备用顶点名字。
-/

namespace Xinghan.BitFiber

open Xinghan.Boundary (Color Proper)
open Xinghan.Kempe (Walk Two)
open Classical

variable {V : Type} {E : V → V → Prop} {pin : V → Prop}
  {c d : V → Color} {u v : V}

def mask (c : V → Color) (u : V) := (c u).1

def Same (pin : V → Prop) (c d : V → Color) := ∀ u, pin u → d u = c u

def Cell (E : V → V → Prop) (pin : V → Prop) (c d : V → Color) :=
  Proper E d ∧ Same pin c d ∧ mask d = mask c

def mono (E : V → V → Prop) (c : V → Color) (u v : V) :=
  E u v ∧ mask c u = mask c v

abbrev Reach (E : V → V → Prop) (c : V → Color) :=
  Walk (mono E c) (fun _ => True)

theorem here (E : V → V → Prop) (c : V → Color) (u : V) : Reach E c u u := .start trivial

theorem together (h : Reach E c u v) : Reach E c u = Reach E c v := by
  funext t
  exact propext ⟨fun l => (Reduction.reverse_walk h).append l,fun l => h.append l⟩

def Free (E : V → V → Prop) (pin : V → Prop) (c : V → Color) (u : V) :=
  ∀ v, Reach E c u v → ¬ pin v

/-- 直接用顶点集合做分量的名字，不需要预先给整张图排序。 -/
abbrev Key (E : V → V → Prop) (pin : V → Prop) (c : V → Color) :=
  {R : V → Prop // ∃ u, Free E pin c u ∧ R = Reach E c u}

noncomputable def tag (E : V → V → Prop) (pin : V → Prop) (c : V → Color)
    (u : V) : Option (Key E pin c) :=
  if h : Free E pin c u then some ⟨Reach E c u,u,h,rfl⟩ else none

theorem tag_eq (pin : V → Prop) (h : Reach E c u v) : tag E pin c u = tag E pin c v := by
  have same := together h
  have eq : Free E pin c u ↔ Free E pin c v := by unfold Free; rw [same]
  by_cases hu : Free E pin c u
  · simp only [tag, hu, eq.mp hu, ↓reduceDIte]
    exact congrArg some (Subtype.ext same)
  · simp only [tag,hu,mt eq.mpr hu,↓reduceDIte]

theorem tag_pin (E : V → V → Prop) (c : V → Color) (h : pin u) :
    tag E pin c u = none := by
  have no : ¬ Free E pin c u := fun f => f _ (here _ _ _) h
  simp [tag,no]

theorem represented (i : Key E pin c) : ∃ u, ¬ pin u ∧ tag E pin c u = some i := by
  obtain ⟨u,free,same⟩ := i.property
  refine ⟨u,free _ (here _ _ _),?_⟩
  simp only [tag,free,↓reduceDIte]
  exact congrArg some (Subtype.ext same.symm)

theorem tag_of_mem (i : Key E pin c) (hi : i.val u) : tag E pin c u = some i := by
  obtain ⟨v,free,same⟩ := i.property
  rw [same] at hi
  rw [← tag_eq pin hi]
  simp only [tag,free,↓reduceDIte]
  exact congrArg some (Subtype.ext same.symm)

def read {I : Type} (σ : I → Bool) : Option I → Bool
  | none => false
  | some i => σ i

def change (a : Color) (b : Bool) : Color := (a.1,a.2 ^^ b)

noncomputable def realize (E : V → V → Prop) (pin : V → Prop) (c : V → Color)
    (σ : Key E pin c → Bool) (u : V) : Color :=
  change (c u) (read σ (tag E pin c u))

theorem change_back (a : Color) (b : Bool) : change (change a b) b = a := by
  simp [change]

theorem valid (hc : Proper E c) (σ : Key E pin c → Bool) :
    Cell E pin c (realize E pin c σ) := by
  refine ⟨?_,fun i hi => ?_,rfl⟩
  · intro i j e eq
    have one := congrArg Prod.fst eq
    have reach : Reach E c i j := (here _ _ _).step (.inl ⟨e,one⟩) trivial
    unfold realize at eq
    rw [tag_eq pin reach] at eq
    apply hc _ _ e
    have back := congrArg (fun a => change a (read σ (tag E pin c j))) eq
    simpa only [change_back] using back
  · simp [realize,tag_pin E c hi,read,change]

theorem encoding_inj (E : V → V → Prop) (pin : V → Prop) (c : V → Color) :
    Function.Injective (realize E pin c) := by
  intro σ τ eq
  funext i
  obtain ⟨u,_,mark⟩ := represented i
  have v := congrArg Prod.snd (congrFun eq u)
  simpa [realize,mark,change,read] using v

def difference (c d : V → Color) (u : V) := (c u).2 ^^ (d u).2

theorem toggle_along {a b g h : Bool} (une : a ≠ b) (vne : g ≠ h) :
    (a ^^ g) = (b ^^ h) := by
  have r : ∀ i j : Bool, i ≠ j → j = !i := by decide
  rw [r _ _ une,r _ _ vne]
  simp

theorem difference_edge (hc : Proper E c) (hd : Proper E d) (same : mask d = mask c)
    (e : mono E c u v) : difference c d u = difference c d v := by
  have eq : mask d u = mask d v := by rw [same,e.2]
  exact toggle_along (fun h => hc _ _ e.1 (Prod.ext e.2 h)) (fun h => hd _ _ e.1 (Prod.ext eq h))

theorem difference_path (hc : Proper E c) (hd : Proper E d) (same : mask d = mask c)
    (p : Reach E c u v) : difference c d u = difference c d v := by
  induction p with
  | start => rfl
  | step _ e _ ih =>
    rcases e with e|e
    · exact ih.trans (difference_edge hc hd same e)
    · exact ih.trans (difference_edge hc hd same e).symm

noncomputable def extract (E : V → V → Prop) (pin : V → Prop) (c d : V → Color)
    (i : Key E pin c) : Bool := difference c d (choose i.property)

theorem bit_at (hc : Proper E c) (hd : Cell E pin c d) (u : V) :
    read (extract E pin c d) (tag E pin c u) = difference c d u := by
  unfold tag
  split
  next free =>
    let i : Key E pin c := ⟨Reach E c u,u,free,rfl⟩
    have e : Reach E c u = Reach E c (choose i.property) := (choose_spec i.property).2
    have seen : Reach E c (choose i.property) u := e ▸ here E c u
    exact difference_path hc hd.1 hd.2.2 seen
  next locked =>
    obtain ⟨j,refute⟩ := not_forall.mp locked
    have h : Reach E c u j := by
      exact Classical.byContradiction (fun no => refute (fun r => (no r).elim))
    rw [difference_path hc hd.1 hd.2.2 h]
    have p := hd.2.1 j (Classical.byContradiction (fun no => refute (fun _ => no)))
    simp [read,difference,p]

theorem recover (hc : Proper E c) (hd : Cell E pin c d) :
    realize E pin c (extract E pin c d) = d := by
  funext i
  rw [realize,bit_at hc hd]
  exact Prod.ext (congrFun hd.2.2.symm i) (by simp [change,difference])

/-- 全部实现与独立翻转位精确一一对应。 -/
theorem code_iff (hc : Proper E c) :
    Cell E pin c d ↔ ∃ σ, realize E pin c σ = d ∧
      ∀ τ, realize E pin c τ = d → τ = σ := by
  constructor
  · intro hd
    exact ⟨_,recover hc hd,fun τ h => encoding_inj E pin c (h.trans (recover hc hd).symm)⟩
  · rintro ⟨σ,rfl,_⟩
    exact valid hc σ

theorem key_table {l : List V} (support : ∀ i, ¬ pin i → i ∈ l)
    (E : V → V → Prop) (c : V → Color) :
    ∃ ids : List (Key E pin c), ids.Nodup ∧ ∀ i, i ∈ ids := by
  obtain ⟨ids,nd,inc⟩ := OrbitCount.unique_cover (l.filterMap (tag E pin c))
  refine ⟨ids,nd,fun i => inc ?_⟩
  obtain ⟨u,unlocked,mark⟩ := represented i
  exact List.mem_filterMap.mpr ⟨u,support u unlocked,mark⟩

end Xinghan.BitFiber
