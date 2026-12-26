import Reduction
import Euler

/-!
# 五邻点问题的精确位置
这个文件没有把待证的命题设为公理。FourFor、FiveFor 和 Density 都是命题的名字。
-/

namespace Xinghan.Reduction

open Xinghan.Boundary (Color Proper Colorable)

variable {V : Type} {G H : Graph V} {s t : List V} {v : V}

theorem repeat_of_small {c : V → Color} {l : List Color} (hn : t.Nodup)
    (lt : l.length < t.length) (hit : t.map c ⊆ l) :
    ∃ a b, a ∈ t ∧ b ∈ t ∧ a ≠ b ∧ c a = c b := by
  apply Classical.byContradiction
  intro h
  have nd : (t.map c).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun {a b} ha hb ab e => h ⟨a,b,ha,hb,ab,e⟩) hn
  have z := nd.length_le_of_subset hit
  rw [List.length_map] at z
  omega

/-- 五个邻点、四个色位时，两次复用恰好是可补中心的条件。 -/
theorem double_iff (ht : Rim G v t) (len : t.length = 5) :
    DoubleUse G v ↔ Colorable G.edge := by
  classical
  constructor
  · rintro ⟨c,a,b,x,y,hc,ha,hb,hx,hy,ab,xy,xa,ya,e₁,e₂⟩
    apply Classical.byContradiction
    intro bad
    have m : palette ⊆ t.map c := by
      intro k _
      apply Classical.byContradiction
      intro no
      exact bad (restore hc (k := k) fun z h e =>
        no (List.mem_map.mpr ⟨z,(ht.2 z).mpr h,e⟩))
    have u := fifth_slot (keep_cover m ((ht.2 b).mpr hb) ab e₁)
      ((List.mem_erase_of_ne xa).mpr ((ht.2 x).mpr hx))
      ((List.mem_erase_of_ne ya).mpr ((ht.2 y).mpr hy)) xy e₂
    rw [List.length_erase_of_mem ((ht.2 a).mpr ha)] at u
    omega
  · rintro ⟨c,hc⟩
    have len3 : (palette.erase (c v)).length = 3 := by
      rw [List.length_erase_of_mem (allColors _)]
      rfl
    have hit : t.map c ⊆ palette.erase (c v) := by
      intro k hk
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hk
      exact (List.mem_erase_of_ne (Ne.symm (hc _ _ ((ht.2 z).mp hz)))).mpr (allColors _)
    obtain ⟨a,b,ha,hb,ab,e⟩ := repeat_of_small ht.1 (by omega) hit
    have hit' : (t.erase a).map c ⊆ palette.erase (c v) := by
      intro k hk
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hk
      exact hit (List.mem_map.mpr ⟨z,List.mem_of_mem_erase hz,rfl⟩)
    have lt : (palette.erase (c v)).length < (t.erase a).length := by
      rw [List.length_erase_of_mem ha]
      omega
    obtain ⟨x,y,hx,hy,xy,f⟩ := repeat_of_small (ht.1.erase a) lt hit'
    have gone : a ∉ t.erase a := ht.1.not_mem_erase
    exact ⟨c,a,b,x,y,fun u w e => hc u w e.1,(ht.2 _).mp ha,(ht.2 _).mp hb,
      (ht.2 _).mp (List.mem_of_mem_erase hx),(ht.2 _).mp (List.mem_of_mem_erase hy),
      ab,xy,fun he => gone (he ▸ hx),fun he => gone (he ▸ hy),e,f⟩

/-- 真正的无条件子类定理。每个非空子式都能找到度至多四的点时，排除 K₅ 即可。 -/
def HereditaryLow (G : Graph V) (k : Nat) : Prop :=
  ∀ H s, Minor G H → Supports H s → s ≠ [] →
    ∃ v, v ∈ s ∧ ∃ t, Rim H v t ∧ t.length ≤ k

theorem four_of_low (hs : Supports G s) (sparse : HereditaryLow G 4)
    (excluded : ∀ H, Minor G H → ¬ K5 H) : Colorable G.edge := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨H,t,m,h⟩ := minimal hs bad
  obtain ⟨v,hv,l,hl,le⟩ := sparse H t m h.supp h.nonempty
  have := h.min_five (excluded H m) hv hl
  omega

/-- 只用边数约束，不调用平面性。 -/
def Budget (G : Graph V) : Prop :=
  ∀ H s, Minor G H → Supports H s → Euler.Counts H.edge s

theorem low_of_budget (b : Budget G) : HereditaryLow G 5 := by
  intro H s m hs ne
  obtain ⟨v,hv,t,nd,all,le⟩ := Euler.low hs.1 hs.2 ne (b H s m hs)
  exact ⟨v,hv,t,⟨nd,all⟩,le⟩

/-- 排除能沿团接口分成两块更小支撑的情形。 -/
def Split (G : Graph V) (s : List V) : Prop :=
  ∃ (H J : Graph V) (l r : List V),
    Supports H l ∧ Supports J r ∧ l.length < s.length ∧ r.length < s.length ∧
    (∀ x y, G.edge x y ↔ H.edge x y ∨ J.edge x y) ∧
    ∀ x y, Boundary.Seam H.edge J.edge x → Boundary.Seam H.edge J.edge y →
      x ≠ y → H.edge x y ∧ J.edge x y

theorem Critical.no_split (h : Critical G s) : ¬ Split G s := by
  rintro ⟨H,J,l,r,lh,rj,lt,rt,edge,clique⟩
  have a := h.smaller H l (.sub fun x y e => (edge x y).mpr (.inl e)) lh lt
  have b := h.smaller J r (.sub fun x y e => (edge x y).mpr (.inr e)) rj rt
  obtain ⟨c,hc⟩ := (Boundary.clique_iff clique).mpr ⟨a,b⟩
  exact h.bad ⟨c, fun x y e => hc x y ((edge x y).mp e)⟩

/-- 适用于任意对取子式封闭的图类。 -/
def FourFor (P : Graph V → Prop) : Prop :=
  ∀ G s, P G → Supports G s → Colorable G.edge

def FiveFor (P : Graph V → Prop) : Prop :=
  ∀ G s v t, P G → Supports G s → ¬ Split G s →
    v ∈ s → Rim G v t → t.length = 5 →
    Colorable (cut G v).edge → Singles G v → DoubleUse G v

theorem reduce_five {P : Graph V → Prop}
    (down : ∀ G H, P G → Minor G H → P H)
    (exclude : ∀ G, P G → ¬ K5 G)
    (bound : ∀ G, P G → HereditaryLow G 5) :
    FourFor P ↔ FiveFor P := by
  constructor
  · intro all G s v t p hs _ _ ht len _ _
    exact (double_iff ht len).mpr (all G s p hs)
  · intro five G s p hs
    apply Classical.byContradiction
    intro bad
    obtain ⟨H,r,m,h⟩ := minimal hs bad
    have ph := down _ _ p m
    obtain ⟨v,hv,t,ht,le⟩ := bound _ p _ _ m h.supp h.nonempty
    have lo := h.min_five (exclude _ ph) hv ht
    have len : t.length = 5 := by omega
    exact h.no_double ht le (five H r v t ph h.supp h.no_split hv ht len
      (h.deleted hv) (h.singles v))

/-- 已证的精确等价，限定每个子式都带平面边数界。 -/
def Counted (G : Graph V) : Prop := Planar G ∧ Budget G

theorem counted_iff : FourFor (@Counted V) ↔ FiveFor (@Counted V) := by
  apply reduce_five
  · exact fun _ _ p m => ⟨planarMinor p.1 m, fun _ _ n => p.2 _ _ (.trans m n)⟩
  · exact fun G p => (p.1 G (selfMinor G)).1
  · exact fun _ p => low_of_budget p.2

/-- 传统平面图边数界。Closure.lean 将由禁子式条件证明。 -/
def Density (V : Type) : Prop :=
  ∀ (G : Graph V) s, Planar G → Supports G s → Euler.Counts G.edge s

/-- 目标的名字本身不含计数假定，也不含局部延拓假定。 -/
def FourColor : Prop := ∀ V : Type, FourFor (@Planar V)

def DensityLaw : Prop := ∀ V : Type, Density V
def MissingFive : Prop := ∀ V : Type, FiveFor (@Planar V)

theorem planar_iff (density : Density V) : FourFor (@Planar V) ↔ FiveFor (@Planar V) := by
  exact reduce_five (fun _ _ p m => planarMinor p m)
    (fun G p => (p G (selfMinor G)).1)
    (fun _ p => low_of_budget fun H s m hs => density H s (planarMinor p m) hs)

theorem target_iff (density : DensityLaw) : FourColor ↔ MissingFive :=
  ⟨fun f V => (planar_iff (density V)).mp (f V),
   fun f V => (planar_iff (density V)).mpr (f V)⟩

/-- 先写成条件句。Closure.lean 将消去第一个输入。 -/
theorem conditional_four_color (density : DensityLaw) (five : MissingFive) : FourColor :=
  (target_iff density).mpr five

end Xinghan.Reduction
