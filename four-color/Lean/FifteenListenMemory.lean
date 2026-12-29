import FifteenListenCount

/-!
同一张开口立方体的两种记忆任务。保存允许的所有未来读数，逐一证明给出的编号够用，也证明再少一个编号就必然出错。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}
variable {x y : State}

abbrev Table := Nat → P
def Fixed (d b : Table) := ∀ h, readout d h = readout b h

def Fits (adm : Table → Table → Prop) (n : Nat) (code : Table → Nat) :=
  (∀ d,code d < n) ∧ (∀ d b, code d=code b → adm d b)

def Least (adm : Table → Table → Prop) (n : Nat) (code : Table → Nat) :=
  Fits adm n code ∧ (∀ m other, Fits adm m other → n≤m)

theorem counted {adm : Table → Table → Prop} {n : Nat} {code : Table → Nat}
    (v : Nat → Table) (r : ∀ d, code d<n)
    (t : ∀ d b, adm d b ↔ code d=code b)
    (u : ∀ i<n, code (v i)=i) : Least adm n code := by
  refine ⟨⟨r,fun d b => (t d b).mpr⟩,?_⟩
  intro m g h
  apply Recall.cardinal (fun i => g (v i)) (fun i _ => h.1 _)
  intro i hi j hj e
  exact (u i hi).symm.trans (((t _ _).mp (h.2 _ _ e)).trans (u j hj))

theorem fixed_iff (d b : Table) : Fixed d b ↔ sealed d=sealed b := sealed_iff concrete

theorem only_outside : Least Fixed 10 (fun d => id3 (sealed d)) := by
  refine counted (fun i => fill (exhibit (resume3 i))) (fun _ => (name3 _).1) ?_ ?_
  · intro d b
    rw [fixed_iff]
    exact ⟨congrArg id3,fun h => (name3 _).2.symm.trans ((congrArg resume3 h).trans (name3 _).2)⟩
  intro i hi
  rw [full,number3 hi]

theorem open_inside : Least All 243 (fun d => rank (save d)) := by
  refine counted (fun i => fill (back i)) (fun _ => into _) ?_ ?_
  · intro d b
    rw [all_iff]
    exact ⟨congrArg rank,fun h => (unrank _).symm.trans ((congrArg back h).trans (unrank _))⟩
  intro i hi
  rw [saved,onto hi]

end Xinghan.Marked.Listen
