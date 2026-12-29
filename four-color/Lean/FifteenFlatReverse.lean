import FifteenFlatSigns

/-!
反向。对不同投影组成的仿射表，任意一次真的切分都分成等大的两半。
-/
namespace Xinghan.Marked.Flat

open Sector
variable {ι : Type}

theorem twice (x y z : Mask ι) : fourth x y (fourth x y z)=z := by
  funext i;unfold fourth plus
  cases x i <;> cases y i <;> cases z i <;> rfl

theorem translation (s : Table ι) (x y : Mask ι) (f : s.Nodup) :
    (s.map (fourth x y)).Nodup := by
  induction s with
  | nil => simp
  | cons a s ih =>
    obtain ⟨t,u⟩ := List.nodup_cons.mp f
    refine List.nodup_cons.mpr ⟨fun e => t ?_,ih u⟩
    obtain ⟨z,b,c⟩ := List.mem_map.mp e
    have k := congrArg (fourth x y) c
    rw [twice,twice] at k;exact k ▸ b

theorem side_mem {s : Table ι} {x w b} : x ∈ side s w b ↔ x ∈ s ∧ linear w x=b := by
  simp [side]

theorem slice {s : Table ι} (a : affine s) (w b) : affine (side s w b) := by
  intro x p y q z r
  obtain ⟨t,u⟩ := side_mem.mp p
  obtain ⟨e,h⟩ := side_mem.mp q
  obtain ⟨l,k⟩ := side_mem.mp r
  exact side_mem.mpr ⟨a _ t _ e _ l,by simp [four_parity,u,h,k]⟩

theorem two_halves {s : Table ι} (a : affine s) (f : s.Nodup) (w)
    (l : side s w false≠[]) (r : side s w true≠[]) :
    (side s w false).length=(side s w true).length := by
  obtain ⟨x,u⟩ := List.exists_mem_of_ne_nil _ l
  obtain ⟨y,v⟩ := List.exists_mem_of_ne_nil _ r
  obtain ⟨g,b⟩ := side_mem.mp u
  obtain ⟨h,c⟩ := side_mem.mp v
  have p : ((side s w false).map (fourth x y)).Perm (side s w true) := by
    apply (List.perm_ext_iff_of_nodup (translation _ _ _ (distinct_side f _ _))
      (distinct_side f _ _)).mpr
    intro z
    rw [List.mem_map]
    constructor
    · rintro ⟨t,j,rfl⟩
      obtain ⟨m,n⟩ := side_mem.mp j
      exact side_mem.mpr ⟨a _ g _ h _ m,by simp [four_parity,b,c,n]⟩
    intro j
    obtain ⟨m,n⟩ := side_mem.mp j
    exact ⟨_,side_mem.mpr ⟨a _ g _ h _ m,by simp [four_parity,b,c,n]⟩,twice _ _ _⟩
  simpa only [List.length_map] using p.length_eq


theorem affine_parity {s : Table ι} (f : s.Nodup) (a : affine s) (n : 2≤s.length) :
    moment s []=false := by
  obtain ⟨i,u,v⟩ := split_column f n
  have e := two_halves a f [i] v u
  have t := length_sum s [i]
  rw [constant_term];simp;omega

theorem next_moment (s : Table ι) (i : ι) (q : List ι) :
    moment s (i::q)=moment (side s [i] true) q := by
  simp [moment,side,select,linear,parity,test]
  exact same _ _ _ fun _ _ => rfl

theorem enough {s : Table ι} {d} (f : s.Nodup) (a : affine s)
    (n : 2^(d+1)≤s.length) : dark s d := by
  induction d generalizing s with
  | zero =>
    intro q h
    have r : q=[] := List.eq_nil_of_length_eq_zero (by omega)
    exact r.symm ▸ affine_parity f a n
  | succ d ih =>
    rw [Nat.pow_succ] at n
    intro q h
    match q with
    | [] =>
      have := Nat.pow_pos (n:=d+1) (by decide : 0<2)
      exact affine_parity f a (by omega)
    | i::l =>
      rw [next_moment]
      by_cases y : side s [i] true=[]
      · rw [y];rfl
      have z := length_sum s [i]
      have big : 2^(d+1)≤(side s [i] true).length := by
        by_cases x : side s [i] false=[]
        · rw [x,List.length_nil] at z;omega
        have := two_halves a f [i] x y
        omega
      exact ih (distinct_side f _ _) (slice a _ _) big l (by simpa using h)

theorem equality_case {s : Table ι} {d} (f : s.Nodup) (n : s.length=2^(d+1)) :
    dark s d ↔ affine s :=
  ⟨fun h => rigid f h n, fun a => enough f a (Nat.le_of_eq n.symm)⟩

end Xinghan.Marked.Flat
