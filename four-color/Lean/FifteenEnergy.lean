import FifteenPorts

/-!
标记侧的变分问题。代价取 L × 圆点总数 + 双点边数，L 可以取任意正整数。
只在读数非零的标记中降能。本文件不假设所有图都有这样的标记。
-/

namespace Xinghan.Marked

open Q Classical
variable {E : Type} {x y u : E} {fs : List (Star E)} {v : Star E}

def Hit (v : Star E) (x : E) := x = v.1 ∨ x = v.2.1 ∨ x = v.2.2

theorem hit_cycle (x y u t : E) : Hit (x,y,u) t ↔ Hit (y,u,x) t := by
  simp only [Hit]; grind only

def Site (fs : List (Star E)) (x y u : E) :=
  x ≠ y ∧ y ≠ u ∧ u ≠ x ∧ x ∈ edges fs ∧ y ∈ edges fs ∧ u ∈ edges fs ∧
    ∀ c, Proper fs c → distinct (c x) (c y) (c u)

theorem hit_mem (h : v ∈ fs) (t : Hit v x) : x ∈ edges fs := by
  have q := edge_covers fs v h
  simp only [List.mem_eraseDups] at q
  rcases t with e|e|e
  · exact e.symm ▸ q.1
  · exact e.symm ▸ q.2.1
  exact e.symm ▸ q.2.2

theorem site_mem (h : NoLoop fs) (m : (x,y,u) ∈ fs) : Site fs x y u := by
  obtain ⟨a,b,c⟩ := h _ m
  exact ⟨a,b,c,hit_mem m (.inl rfl),hit_mem m (.inr (.inl rfl)),hit_mem m (.inr (.inr rfl)),
    fun _ t => (sum_zero_iff _ _ _).mp (t _ m)⟩

theorem Site.rot (h : Site fs x y u) : Site fs y u x := by
  obtain ⟨a,b,c,i,j,k,t⟩ := h
  refine ⟨b,c,a,j,k,i,?_⟩
  intro f p
  obtain ⟨e,g,l⟩ := t f p
  exact ⟨g,l,e⟩

theorem Site.flip (h : Site fs x y u) : Site fs x u y := by
  obtain ⟨a,b,c,i,j,k,t⟩ := h
  refine ⟨Ne.symm c,Ne.symm b,Ne.symm a,i,k,j,?_⟩
  intro f p
  obtain ⟨e,g,l⟩ := t f p
  exact ⟨Ne.symm l,Ne.symm g,Ne.symm e⟩

def cost (L : Nat) : P → Nat
  | .z => 0
  | .a => L
  | .b => L + L + 1

def energy (L : Nat) : List E → (E → P) → Nat
  | [], _ => 0
  | e::s,d => cost L (d e) + energy L s d

variable [DecidableEq E] {L : Nat} {d t : E → P}

theorem Site.cover (h : Site fs x y u) : onStar (names fs) (x,y,u) := by
  obtain ⟨_,_,_,i,j,k,_⟩ := h
  simpa only [onStar,names,mem_dedup] using And.intro i (And.intro j k)

def score (fs : List (Star E)) := Z (names fs) fs

def Low (fs : List (Star E)) (L : Nat) (d : E → P) :=
  score fs d ≠ 0 ∧ ∀ t, score fs t ≠ 0 → energy L (names fs) d ≤ energy L (names fs) t

theorem minimize (L : Nat) {d : E → P} (h : score fs d ≠ 0) : ∃ t, Low fs L t := by
  by_cases p : ∀ t, score fs t ≠ 0 → energy L (names fs) d ≤ energy L (names fs) t
  · exact ⟨d,h,p⟩
  simp only [not_forall,Nat.not_le] at p
  obtain ⟨t,k,e⟩ := p
  exact minimize L k
termination_by energy L (names fs) d

theorem Low.move (h : Low fs L d) (e : score fs t ≠ 0)
    (k : energy L (names fs) t ≤ energy L (names fs) d) : Low fs L t :=
  ⟨e,fun b j => Nat.le_trans k (h.2 b j)⟩

theorem energy_bump (L : Nat) (s : List E) (hs : s.Nodup) (hx : x ∈ s) (i : P) (d : E → P) :
    energy L s (bump x i d) + cost L (d x) = energy L s d + cost L (d x+i) := by
  induction s with
  | nil => simp at hx
  | cons y s ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hs
    rw [energy,energy]
    rcases List.mem_cons.mp hx with rfl|h
    · rw [bump_at]
      have a : ∀ z ∈ s, bump x i d z = d z :=
        fun z hz => bump_off (fun e : z = x => hn (e ▸ hz)) ..
      have b (l : List E) (f : ∀ z ∈ l, bump x i d z = d z) :
          energy L l (bump x i d) = energy L l d := by
        induction l with
        | nil => rfl
        | cons t l j =>
          rw [energy,energy,f _ List.mem_cons_self,j (fun _ m => f _ (List.mem_cons_of_mem _ m))]
      rw [b s a]; omega
    have ne : y ≠ x := fun e => hn (e.symm ▸ h)
    rw [bump_off ne]
    have := ih ht h
    omega

theorem Site.diag_energy (h : Site fs x y u) (L : Nat) (d : E → P) (i : P) :
    energy L (names fs) (diag (x,y,u) i d) + (cost L (d x) + cost L (d y) + cost L (d u)) =
    energy L (names fs) d + (cost L (d x+i) + cost L (d y+i) + cost L (d u+i)) := by
  have a := energy_bump L _ (names_nodup fs) h.cover.1 i d
  have b := energy_bump L _ (names_nodup fs) h.cover.2.1 i (bump x i d)
  have c := energy_bump L _ (names_nodup fs) h.cover.2.2 i (bump y i (bump x i d))
  simp only [bump_off (Ne.symm h.1),bump_off (Ne.symm h.rot.1),bump_off h.rot.rot.1] at a b c
  simp only [diag] at a b c ⊢
  omega

theorem Site.tilt_energy (h : Site fs x y u) (L : Nat) (d : E → P) (i : P) :
    energy L (names fs) (tilt (x,y,u) i d) + (cost L (d x) + cost L (d y)) =
    energy L (names fs) d + (cost L (d x+i) + cost L (d y+ -i)) := by
  have a := energy_bump L _ (names_nodup fs) h.cover.1 i d
  have b := energy_bump L _ (names_nodup fs) h.cover.2.1 (-i) (bump x i d)
  simp only [bump_off (Ne.symm h.1)] at b
  simp only [tilt] at a b ⊢
  omega

theorem Site.steady (h : Site fs x y u) (d : E → P) (i : P) :
    score fs (diag (x,y,u) i d) = score fs d := by
  rw [score,Z,← read_diag _ (names_nodup fs) _ h.cover]
  have eq : (fun c => exp (i * total (x,y,u) c) * test fs c) = test fs := by
    funext c
    by_cases t : Proper fs c
    · have r := ((split_iff _ _ _).mp (h.2.2.2.2.2.2 c t)).1
      rw [total,r,timesz,exp_zero,one_mul]
    rw [test_bad _ _ t,mul0]
  rw [eq]
  rfl

theorem Site.split (h : Site fs x y u) (d : E → P) :
    score fs d = score fs (tilt (x,y,u) .a d) + score fs (tilt (x,y,u) .b d) := by
  unfold score Z
  rw [← read_tilt _ (names_nodup fs) _ h.cover,← read_tilt _ (names_nodup fs) _ h.cover,← read_add]
  congr 1
  funext c
  rw [← spread,atimes,btimes]
  by_cases t : Proper fs c
  · have ne := (h.2.2.2.2.2.2 c t).1
    simp only [turn]
    rw [two _ (fun a => ne ((cancelp _ _).mp a)),one_mul]
  rw [test_bad _ _ t,mul0]

end Xinghan.Marked
