import Density
import Light
import Fan

/-!
# 不以 Euler 公式作前提的归约
复核终点是 four_iff_five，而非 FourColor 本身。
-/

namespace Xinghan.Reduction

open Xinghan.Boundary (Color Proper Colorable)

variable {V : Type} {G : Graph V} {s t : List V} {v : V}

theorem noFan (pl : Planar G) : ExcludeFan G := by
  intro v x y u l r h xu xr yr
  exact fan_forbidden pl h.nd h.spoke h.path xu xr yr

theorem density_proved : DensityLaw := by
  intro V
  exact density_of_light (fun _ _ pl hs e => light_of_no_fan hs (noFan pl) e)

theorem planar_edges (pl : Planar G) (hs : Supports G s) (large : 3 ≤ s.length) :
    ∃ m : Nat, Euler.degreeSum G.edge s = 2*m ∧ m + 6 ≤ 3*s.length :=
  Euler.counts_iff_edges.mp (density_proved V G s pl hs) large

theorem planar_low (pl : Planar G) : HereditaryLow G 5 :=
  low_of_budget fun H s m hs => density_proved V H s (planarMinor pl m) hs

/-- 一般目标与五点复用条件逻辑等价。两端都没有单独被证明。 -/
theorem four_iff_five : FourColor ↔ MissingFive := target_iff density_proved

/-- 五点着色恰好合并一个无序对，允许这个对的方向互换。 -/
def JustOne (G : Graph V) (v : V) (c : V → Color) : Prop :=
  ∃ a b, G.edge v a ∧ G.edge v b ∧ a ≠ b ∧ c a = c b ∧
    ∀ x y, G.edge v x → G.edge v y → x ≠ y → c x = c y →
      ((x = a ∧ y = b) ∨ (x = b ∧ y = a))

theorem one_of_no_double (ht : Rim G v t) (len : t.length = 5)
    (no : ¬ DoubleUse G v) {c : V → Color} (hc : Proper (cut G v).edge c) :
    JustOne G v c := by
  have short : palette.length < t.length := by rw [len]; exact Nat.lt_succ_self 4
  obtain ⟨a,b,ha,hb,ab,eq⟩ := repeat_of_small (c := c) ht.1 short (fun {_} _ => allColors _)
  have va := (ht.2 a).mp ha
  have vb := (ht.2 b).mp hb
  refine ⟨a,b,va,vb,ab,eq,?_⟩
  intro x y vx vy xy cxy
  by_cases xa : x = a
  · by_cases yb : y = b
    · exact Or.inl ⟨xa,yb⟩
    · exact False.elim (no ⟨c,b,a,x,y,hc,vb,va,vx,vy,ab.symm,xy,xa ▸ ab,yb,eq.symm,cxy⟩)
  · by_cases ya : y = a
    · by_cases xb : x = b
      · exact Or.inr ⟨xb,ya⟩
      · exact False.elim (no ⟨c,b,a,x,y,hc,vb,va,vx,vy,ab.symm,xy,xb,ya ▸ ab,eq.symm,cxy⟩)
    · exact False.elim (no ⟨c,a,b,x,y,hc,va,vb,vx,vy,ab,xy,xa,ya,eq,cxy⟩)

/-- 以边界上的单次复用、全部双色路与图样的唯一重复来描述障碍。 -/
def Obstruction : Prop :=
  ∃ (V : Type) (G : Graph V) (s : List V) (v : V) (t : List V),
    Planar G ∧ Supports G s ∧ ¬ Split G s ∧ v ∈ s ∧ Rim G v t ∧ t.length = 5 ∧
    Colorable (cut G v).edge ∧ Singles G v ∧ AllLinked G v ∧
    ∀ c, Proper (cut G v).edge c → JustOne G v c

theorem obstruction_iff : Obstruction ↔ ¬ FourColor := by
  classical
  constructor
  · rintro ⟨V,G,s,v,t,pl,hs,_,_,ht,len,_,_,_,one⟩ all
    obtain ⟨c,a,b,x,y,hc,va,vb,vx,vy,ab,xy,xa,ya,eq,exy⟩ :=
      (double_iff ht len).mpr (all V G s pl hs)
    obtain ⟨u,w,_,_,_,_,same⟩ := one c hc
    have f := same a b va vb ab eq
    have g := same x y vx vy xy exy
    rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> contradiction
  · intro notAll
    apply Classical.byContradiction
    intro no
    apply notAll
    intro V G s pl hs
    apply Classical.byContradiction
    intro bad
    obtain ⟨H,u,m,h⟩ := minimal hs bad
    have ph := planarMinor pl m
    obtain ⟨v,hv,t,ht,le⟩ := planar_low pl H u m h.supp h.nonempty
    have lo := h.min_five (ph H (selfMinor H)).1 hv ht
    have len : t.length = 5 := by omega
    exact no ⟨V,H,u,v,t,ph,h.supp,h.no_split,hv,ht,len,h.deleted hv,
      h.singles v, h.linked v,fun _ hc => one_of_no_double ht len (h.no_double ht le) hc⟩

end Xinghan.Reduction
