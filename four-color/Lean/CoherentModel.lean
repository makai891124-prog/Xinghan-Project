import CoherentWire

/-!
# 只保留两单位总量和方向符号的一份抽象模型

两对开关彼此独立，每对需要一次翻转。即使冻结任意一位，另一对中仍有
连续两次更新见证的负二环。这里没有给出图、三角面表或者真实十步轨迹。
-/

namespace Xinghan.CoherentModel

open Classical
open Xinghan.CoherentTrap (Edge fire Walk)
open Xinghan.ReturnOrder (Frozen set set_at set_off)

abbrev Index := Bool × Bool
abbrev State := Index → Bool

def keys : List Index := [(false,false),(false,true),(true,false),(true,true)]

def turn (s : State) (i : Index) := if i.2 then !(s (i.1,false)) else s (i.1,true)

def loadAt (s : State) (i : Index) : Int := if s i ≠ turn s i then 5 else 0

theorem pair_total (s : State) (g : Bool) :
    loadAt s (g,false) + loadAt s (g,true) = 5 := by
  by_cases eq : s (g,false) = s (g,true)
  · simp [loadAt,turn,eq]
  have diff : s (g,true) = !s (g,false) := Bool.eq_not_of_ne (Ne.symm eq)
  simp [loadAt,turn,diff]

theorem model_total (s : State) : (keys.map (loadAt s)).sum = 10 := by
  have u := pair_total s false
  have v := pair_total s true
  simp only [keys,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons]
  omega

theorem model_no_self (s : State) (i : Index) (b : Bool) : turn (set i b s) i = turn s i := by
  obtain ⟨g,k⟩ := i
  cases k <;> simp [turn,ReturnOrder.set]

theorem model_no_fixed (s : State) : ¬ ∀ i ∈ keys, turn s i = s i := by
  intro h
  have z : (keys.map (loadAt s)).sum = 0 := by
    apply SignCube.sum_zero
    intro i m
    simp [loadAt,h i m]
  rw [model_total] at z
  contradiction

theorem model_pair (a : State) (L : List Index) (g : Bool)
    (mi : (g,false) ∈ L) (mj : (g,true) ∈ L) :
    ∃ b, Walk L turn (Frozen L a) (g,false) b (g,false) (!b) := by
  let i : Index := (g,false)
  let j : Index := (g,true)
  let s := set i true (set j false a)
  let r := fire turn s i
  let t := fire turn r j
  have start : Frozen L a a := fun _ _ => rfl
  have put {y} (hy : Frozen L a y) (k) (b) (mk : k ∈ L) : Frozen L a (ReturnOrder.set k b y) :=
    (hy.set k b).subset (List.cons_subset.mpr ⟨mk,List.Subset.refl _⟩)
  have hs : Frozen L a s := put (put start j false mj) i true mi
  have hr : Frozen L a r := put hs i _ mi
  have ht : Frozen L a t := put hr j _ mj
  have si : s i = true := set_at _ _ _
  have sj : s j = false := by simp [s,i,j,ReturnOrder.set]
  have ri : r i = false := by unfold r; rw [fire,set_at]; exact sj
  have rj : r j = false := (set_off _ _ (show j ≠ i by simp [i,j])).trans sj
  have tj : t j = true := by
    unfold t
    rw [fire,set_at]
    change (!r i) = true
    rw [ri]; rfl
  have a₁ : Edge L turn (Frozen L a) i true j false := by
    refine ⟨mi,mj,s,hs,hr,si,?_,?_,?_,.inr ?_⟩
    · change s i ≠ s j
      simp [si,sj]
    · change (!s i) = false
      simp [si]
    · change (!s i) ≠ (!r i)
      simp [si,ri]
    · change s j = !s i
      simp [si,sj]
  have a₂ : Edge L turn (Frozen L a) j false i false := by
    refine ⟨mj,mi,r,hr,ht,rj,?_,rj,?_,.inr (ri.trans rj.symm)⟩
    · change r j ≠ !r i
      simp [ri,rj]
    · change r j ≠ t j
      simp [rj,tj]
  exact ⟨true,.join (.edge a₁) (.edge a₂)⟩

theorem freeze_one_fails (a : State) (k : Index) (L : List Index)
    (rest : ∀ i ∈ keys, i ≠ k → i ∈ L) :
    ∃ i ∈ L, ∃ b, Walk L turn (Frozen L a) i b i (!b) := by
  have other (u : Bool) : (!k.1,u) ∈ L := by
    apply rest
    · have all (p q : Bool) : (p,q) ∈ keys := by cases p <;> cases q <;> simp [keys]
      exact all _ _
    · intro e
      have h : (!k.1) = k.1 := congrArg Prod.fst e
      simp at h
  exact ⟨_,other false,model_pair a L _ (other false) (other true)⟩

end Xinghan.CoherentModel
