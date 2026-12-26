import OrbitCount
import Transport

/-!
# 色名贡献的 24 倍

逐次固定三个异色点的名字，每次只用一次换位比较两组的大小。
这会给出 4、3、2 三个因子，不必列出 24 个排列。
支撑表外不改名，因而适用于有孤立备用名字的顶点类型。
-/

namespace Xinghan.Names

open Xinghan.Kempe (Color Distinct flip_left palette palette_all palette_nodup)
open Xinghan.OrbitCount (size_le)

variable {V X : Type} {s : List V} {l : List X} {x y z w : V}
  {read : X → V → Color} {Q : List Color} {a b : Color}

noncomputable def change (s : List V) (a b : Color) (c : V → Color) (i : V) : Color := by
  classical
  exact if i ∈ s then Kempe.flip a b (c i) else c i

theorem change_at (hx : x ∈ s) (a b : Color) (c : V → Color) :
    change s a b c x = Kempe.flip a b (c x) := by simp [change,hx]

theorem change_off (hx : x ∉ s) (a b : Color) (c : V → Color) :
    change s a b c x = c x := by simp [change,hx]

theorem change_twice (s : List V) (a b : Color) (c : V → Color) :
    change s a b (change s a b c) = c := by
  funext i
  by_cases hi : i ∈ s
  · rw [change_at hi, change_at hi, Kempe.flip_flip]
  · rw [change_off hi, change_off hi]

def block (read : X → V → Color) (l : List X) (x : V) (a : Color) : List X :=
  l.filter (fun u => decide (read u x = a))

theorem mem_block {u : X} :
    u ∈ block read l x a ↔ u ∈ l ∧ read u x = a := by simp [block]

def Stable (read : X → V → Color) (s : List V) (l : List X) (Q : List Color) : Prop :=
  ∀ u ∈ l, ∀ a ∈ Q, ∀ b ∈ Q, ∃ v ∈ l, read v = change s a b (read u)

/-- 在 x 处已经固定颜色 a 后，其余名字仍可任意换位。 -/
theorem Stable.fix (h : Stable read s l Q) (hx : x ∈ s) (a : Color)
    (nd : Q.Nodup) : Stable read s (block read l x a) (Q.erase a) := by
  intro u hu i hi j hj
  obtain ⟨mu,eu⟩ := mem_block.mp hu
  obtain ⟨v,mv,ev⟩ := h u mu i (List.mem_of_mem_erase hi) j (List.mem_of_mem_erase hj)
  have ai : a ≠ i := fun eq => nd.not_mem_erase (eq ▸ hi)
  have aj : a ≠ j := fun eq => nd.not_mem_erase (eq ▸ hj)
  refine ⟨v,mem_block.mpr ⟨mv,?_⟩,ev⟩
  rw [ev,change_at hx,eu]
  simp [Kempe.flip,ai,aj]

theorem Stable.le (h : Stable read s l Q) (nd : l.Nodup)
    (inj : ∀ u v, read u = read v → u = v) (hx : x ∈ s) (ha : a ∈ Q) (hb : b ∈ Q) :
    (block read l x a).length ≤ (block read l x b).length := by
  let f := fun u => change s a b (read u)
  have fi : ∀ u v, f u = f v → u = v := by
    intro u v eq
    apply inj
    simpa only [f,change_twice] using congrArg (change s a b) eq
  have src : (block read l x a).Nodup := nd.filter _
  have land : ∀ u ∈ block read l x a, f u ∈ (block read l x b).map read := by
    intro u hu
    obtain ⟨mu,eu⟩ := mem_block.mp hu
    obtain ⟨v,mv,ev⟩ := h u mu a ha b hb
    refine List.mem_map.mpr ⟨v,mem_block.mpr ⟨mv,?_⟩,ev⟩
    rw [ev,change_at hx,eu,flip_left]
  simpa only [List.length_map] using size_le src f fi land

def among (read : X → V → Color) (l : List X) (x : V) (Q : List Color) : List X :=
  l.filter (fun u => decide (read u x ∈ Q))

theorem among_cons (read : X → V → Color) (l : List X) (x : V) (na : a ∉ Q) :
    (among read l x (a :: Q)).length =
      (block read l x a).length + (among read l x Q).length := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    unfold among block at *
    simp at ih
    by_cases e : read u x = a
    · simp [e,na,ih]
      omega
    · by_cases m : read u x ∈ Q
      · simp [e,m,ih,Nat.add_assoc]
      · simp [e,m,ih]

theorem partition (read : X → V → Color) (l : List X) (x : V)
    (d : Nat) (nd : Q.Nodup) (eq : ∀ i ∈ Q, (block read l x i).length = d) :
    (among read l x Q).length = Q.length * d := by
  induction Q with
  | nil =>
    have empty : among read l x [] = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      simp [among]
    simp [empty]
  | cons i rest ih =>
    obtain ⟨ni,nu⟩ := List.nodup_cons.mp nd
    rw [among_cons read l x ni, eq i List.mem_cons_self,
      ih nu (fun j hj => eq j (List.mem_cons_of_mem _ hj)),List.length_cons,Nat.succ_mul]
    omega

theorem Stable.count (h : Stable read s l Q) (nd : l.Nodup)
    (inj : ∀ u v, read u = read v → u = v)
    (hx : x ∈ s) (nq : Q.Nodup) (ha : a ∈ Q)
    (cover : ∀ u ∈ l, read u x ∈ Q) :
    l.length = Q.length * (block read l x a).length := by
  have full : among read l x Q = l :=
    List.filter_eq_self.mpr (fun u hu => decide_eq_true (cover u hu))
  have eq : ∀ i ∈ Q, (block read l x i).length = (block read l x a).length :=
    fun i hi => Nat.le_antisymm (h.le nd inj hx hi ha) (h.le nd inj hx ha hi)
  exact (congrArg List.length full.symm).trans (partition read l x _ nq eq)

/-- 选三个彼此不同的固定色名。换名后每份标准化着色对应 24 个有名着色。
    第四个顶点的颜色无需检查。 -/
theorem names_count (read : X → V → Color) (nd : l.Nodup)
    (inj : ∀ u v, read u = read v → u = v)
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (dist : ∀ u ∈ l, read u x ≠ read u y ∧ read u x ≠ read u z ∧ read u y ≠ read u z)
    (stable : ∀ u ∈ l, ∀ a b, ∃ v ∈ l, read v = change s a b (read u))
    (a b c : Color) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    l.length =
      24 * (block read (block read (block read l x a) y b) z c).length := by
  let l₁ := block read l x a
  let l₂ := block read l₁ y b
  let q₁ := palette.erase a
  let q₂ := q₁.erase b
  have d₁ : l₁.Nodup := nd.filter _
  have d₂ : l₂.Nodup := d₁.filter _
  have p₁ : q₁.Nodup := palette_nodup.erase _
  have p₂ : q₂.Nodup := p₁.erase _
  have q₁b : b ∈ q₁ := (List.mem_erase_of_ne ab.symm).mpr (palette_all _)
  have q₂c : c ∈ q₂ := (List.mem_erase_of_ne bc.symm).mpr
    ((List.mem_erase_of_ne ac.symm).mpr (palette_all _))
  have n₁ : q₁.length = 3 := by
    unfold q₁
    rw [List.length_erase_of_mem (palette_all a)]
    rfl
  have n₂ : q₂.length = 2 := by
    unfold q₂
    rw [List.length_erase_of_mem q₁b, n₁]
  have c₁ : ∀ u ∈ l₁, read u y ∈ q₁ := by
    intro u hu
    obtain ⟨mu,ua⟩ := mem_block.mp hu
    have ya : read u y ≠ a := fun e => (dist u mu).1 (ua.trans e.symm)
    exact (List.mem_erase_of_ne ya).mpr (palette_all _)
  have c₂ : ∀ u ∈ l₂, read u z ∈ q₂ := by
    intro u hu
    obtain ⟨mu₁,ub⟩ := mem_block.mp hu
    obtain ⟨mu,ua⟩ := mem_block.mp mu₁
    have za : read u z ≠ a := fun e => (dist u mu).2.1 (ua.trans e.symm)
    have zb : read u z ≠ b := fun e => (dist u mu).2.2 (ub.trans e.symm)
    exact (List.mem_erase_of_ne zb).mpr ((List.mem_erase_of_ne za).mpr (palette_all _))
  have h : Stable read s l palette := fun u hu i _ j _ => stable u hu i j
  have h₁ : Stable read s l₁ q₁ := h.fix hx a palette_nodup
  have h₂ : Stable read s l₂ q₂ := h₁.fix hy b p₁
  have first : l.length = 4 * l₁.length :=
    h.count nd inj hx palette_nodup (palette_all a) (fun _ _ => palette_all _)
  have second : l₁.length = q₁.length * l₂.length := h₁.count d₁ inj hy p₁ q₁b c₁
  have third := h₂.count d₂ inj hz p₂ q₂c c₂
  rw [first,second,third,n₁,n₂]
  change 4 * (3 * (2 * (block read l₂ z c).length)) = 24 * (block read l₂ z c).length
  omega

theorem names_dvd (read : X → V → Color) (nd : l.Nodup)
    (inj : ∀ u v, read u = read v → u = v)
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (dist : ∀ u ∈ l, Distinct (read u) x y z w)
    (stable : ∀ u ∈ l, ∀ a b, ∃ v ∈ l, read v = change s a b (read u)) :
    24 ∣ l.length := by
  have diff := fun u hu => And.intro (dist u hu).pq
    (And.intro (dist u hu).pr (dist u hu).qr)
  exact ⟨_, names_count read nd inj hx hy hz diff stable
    (false,false) (false,true) (true,false) (by simp) (by simp) (by simp)⟩

theorem of_predicate (P : (V → Color) → Prop)
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (dist : ∀ c, P c → Distinct c x y z w)
    (stable : ∀ c, P c → ∀ a b, P (change s a b c))
    {xs : List {c : V → Color // P c}} (nd : xs.Nodup) (all : ∀ u, u ∈ xs) :
    24 ∣ xs.length := by
  refine names_dvd (w := w) Subtype.val nd (fun _ _ => Subtype.ext) hx hy hz
    (fun u _ => dist _ u.property) ?_
  intro u _ a b
  exact ⟨⟨_,stable _ u.property a b⟩,all _,rfl⟩

end Xinghan.Names
