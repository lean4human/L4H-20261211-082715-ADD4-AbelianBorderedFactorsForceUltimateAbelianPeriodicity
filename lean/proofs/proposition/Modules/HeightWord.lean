import Mathlib

/- The height alternates between even and odd levels. At a phase boundary use level one at the intervening odd site. -/
namespace Border
def lo (i : ℕ) := i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6 ∨ i = 7
def hi (i : ℕ) := i = 3 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12
instance (i : ℕ) : Decidable (lo i) := by unfold lo; infer_instance
instance (i : ℕ) : Decidable (hi i) := by unfold hi; infer_instance

def base (p i : ℕ) : ℕ :=
  if p = 0 then (if lo i then 0 else 2) else (if hi i then 3 else 1)

lemma table : ∀ p q : Fin 2, ∀ r : Fin 14,
    (∃ i : Fin 14, base p i + base q ((r.val+14-i.val)%14) = p.val + q.val) ∧
    (∃ i : Fin 14, base p i + base q ((r.val+14-i.val)%14) = p.val + q.val + 4) := by
  decide

def phase (n : ℕ) := Nat.sqrt (n/200)
def val (n : ℕ) := (n/2 + phase n)%14
def H (n : ℕ) :=
  if n%2 = 1 ∧ phase n ≠ phase (n+1) then 1 else base (n%2) (val n)

lemma bounds (n : ℕ) : n%2 ≤ H n ∧ H n ≤ n%2+2 := by
  unfold H base
  split_ifs <;> omega

lemma evenH {n : ℕ} (h : n%2=0) : H n = if lo (val n) then 0 else 2 := by
  simp [H,base,h]
lemma oddH {n : ℕ} (h : n%2=1) : H n = 1 ∨ (H n = 3 ∧ hi (val n) ∧ phase n = phase (n+1)) := by
  simp [H,base,h]; split_ifs <;> simp_all
lemma avoid (i : ℕ) (h : i < 14) (hh : hi i) : ¬ lo i ∧ ¬ lo ((i+1)%14) := by
  unfold hi at hh; unfold lo; omega
lemma steps (n : ℕ) : H (n+1) = H n + 1 ∨ H n = H (n+1) + 1 := by
  by_cases hn : n%2 = 0
  · have hp : phase n = phase (n+1) := by unfold phase; rw [show (n+1)/200=n/200 by omega]
    have hv : val (n+1) = val n := by unfold val; rw [← hp,show (n+1)/2=n/2 by omega]
    rw [evenH hn]
    rcases oddH (show (n+1)%2=1 by omega) with h|⟨h,h',_⟩
    · split <;> omega
    · rw [hv] at h'
      rw [ite_eq_right (avoid (val n) (Nat.mod_lt _ (by decide)) h').1]
      omega
  · rw [evenH (show (n+1)%2=0 by omega)]
    rcases oddH (show n%2=1 by omega) with h|⟨h,h',hp⟩
    · split <;> omega
    · have hv : val (n+1) = (val n+1)%14 := by
        unfold val; rw [← hp,show (n+1)/2=n/2+1 by omega,Nat.add_right_comm]
        omega
      rw [hv,ite_eq_right (avoid (val n) (Nat.mod_lt _ (by decide)) h').2]
      omega
end Border

/- Within two regions of fixed phase, choose opposite shifts to achieve either extremal sum for the endpoint parities. -/
namespace Border

lemma hit (u v : ℕ) (hv : 28 ≤ v)
    (hu : ∀ t ≤ 28, phase (u+t) = phase u)
    (hw : ∀ t ≤ 28, phase (v+1-t) = phase v)
    (a : ℕ) (ha : a = 0 ∨ a = 4) :
    ∃ k ≤ 26, H (u+k) + H (v-k) = u%2 + v%2 + a := by
  let p : Fin 2 := ⟨u%2,by omega⟩
  let q : Fin 2 := ⟨v%2,by omega⟩
  let r : Fin 14 := ⟨(val u+val v)%14,by omega⟩
  have ht : ∃ i : Fin 14, base p i + base q ((r.val+14-i.val)%14) = p.val + q.val + a := by
    rcases ha with rfl|rfl
    · exact (table p q r).1
    · exact (table p q r).2
  obtain ⟨i,hi⟩ := ht
  let j := (i.val+14-val u)%14
  have hj : j ≤ 13 := by unfold j; omega
  refine ⟨2*j,by omega,?_⟩
  have h1 : phase (u+2*j) = phase u := hu _ (by omega)
  have h2 : phase (u+2*j+1) = phase u := by rw [Nat.add_assoc]; exact hu _ (by omega)
  have h3 : phase (v-2*j) = phase v := by
    rw [show v-2*j = v+1-(2*j+1) by omega]; exact hw _ (by omega)
  have h4 : phase (v-2*j+1) = phase v := by
    rw [show v-2*j+1 = v+1-2*j by omega]; exact hw _ (by omega)
  have he : val (u+2*j) = i.val ∧ val (v-2*j) = (r.val+14-i.val)%14 := by
    unfold val
    rw [h1,h3]
    dsimp only [r,j,val]
    omega
  simp only [H,h1,h2,h3,h4,ne_eq,not_true_eq_false,and_false,↓reduceIte,he.1,he.2,
    show (u+2*j)%2=u%2 by omega,show (v-2*j)%2=v%2 by omega]
  exact hi
end Border

/- At least one of three disjoint windows avoids phase boundaries on both sides. -/
namespace Border

lemma window (s t : ℕ) (ht : 100 ≤ t) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ 62 ∧ l%2 = 0 ∧
      (∀ i ≤ 28, phase (s+l+i) = phase (s+l)) ∧
      (∀ i ≤ 28, phase (t-l+1-i) = phase (t-l)) := by
  have h : ∃ l : ℕ, 1 ≤ l ∧ l ≤ 62 ∧ l%2 = 0 ∧ (s+l+28)/200 = (s+l)/200 ∧
      (t-l+1)/200=(t-l+1-28)/200 := by
    by_cases h1 : (s+2+28)/200=(s+2)/200 ∧ (t-2+1)/200=(t-2+1-28)/200
    · exact ⟨2,by decide,by decide,by decide,h1⟩
    by_cases h2 : (s+32+28)/200=(s+32)/200 ∧ (t-32+1)/200=(t-32+1-28)/200
    · exact ⟨32,by decide,by decide,by decide,h2⟩
    exact ⟨62,by decide,by decide,by omega⟩
  obtain ⟨l,hl,hh,hl2,hu,hv⟩ := h
  refine ⟨l,hl,hh,hl2,?_,?_⟩ <;> intro i hi <;> unfold phase <;> congr 1 <;> omega

lemma extremes (s t : ℕ) (ht : 100 ≤ t) :
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ 88 ∧ H (s+i) + H (t-i) ≤ H s + H t) ∧
    (∃ j : ℕ, 1 ≤ j ∧ j ≤ 88 ∧ H s + H t ≤ H (s+j) + H (t-j)) := by
  obtain ⟨l,hl,hh,hl2,hu,hv⟩ := window s t ht
  obtain ⟨i,hi,he⟩ := hit (s+l) (t-l) (by omega) hu hv 0 (Or.inl rfl)
  obtain ⟨j,hj,hf⟩ := hit (s+l) (t-l) (by omega) hu hv 4 (Or.inr rfl)
  have hs := bounds s
  have hT := bounds t
  refine ⟨⟨l+i,by omega,by omega,?_⟩,⟨l+j,by omega,by omega,?_⟩⟩
  · rw [← Nat.add_assoc,← Nat.sub_sub,he]
    omega
  · rw [← Nat.add_assoc,← Nat.sub_sub,hf]
    omega
end Border

/- Count upward steps and use the discrete intermediate value property for the sum of heights. -/
namespace Border
open Finset
def w (n : ℕ) : Fin 2 := if H n < H (n+1) then 1 else 0
def count (s n : ℕ) (a : Fin 2) :=
  ((range n).filter (fun i => w (s+i) = a)).card

lemma stats (s n : ℕ) :
    2 * count s n 1 + H s = H (s+n) + n ∧ count s n 1 + count s n 0 = n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have h (a : Fin 2) : count s (n+1) a = count s n a + if w (s+n) = a then 1 else 0 := by
      simp [count,range_add_one,filter_insert]
      split <;> simp
    rw [h,h,← Nat.add_assoc s n 1]
    rcases steps (s+n) with hp|hp
    · rw [show w (s+n) = 1 by simp [w,hp]]
      norm_num
      omega
    · rw [show w (s+n) = 0 by unfold w; rw [ite_eq_right (by omega)]]
      norm_num
      omega

lemma intermediate (f : ℕ → ℕ) (a b c : ℕ) (hab : a ≤ b)
    (ha : f a ≤ c) (hb : c ≤ f b)
    (h : ∀ i, a ≤ i → i < b → f (i+1) ≤ f i + 2)
    (he : ∀ i, a ≤ i → i ≤ b → f i % 2 = c % 2) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ f i = c := by
  induction b,hab using Nat.le_induction with
  | base => exact ⟨a,by omega⟩
  | succ b hab ih =>
    by_cases hc : c ≤ f b
    · obtain ⟨i,hi,hi',hf⟩ := ih hc (fun i hi hi' => h i hi (by omega)) (fun i hi hi' => he i hi (by omega))
      exact ⟨i,by omega⟩
    · have := h b hab (by omega)
      have := he (b+1) (by omega) le_rfl
      exact ⟨b+1,by omega⟩

lemma border (s n : ℕ) (hn : 100 ≤ n) :
    ∃ i : ℕ, 0 < i ∧ i < n ∧ ∀ a, count s i a = count (s+(n-i)) i a := by
  let t := s+n
  let f (i : ℕ) := H (s+i) + H (t-i)
  let c := H s + H t
  have hl (i : ℕ) (hi : i < 88) : f (i+1) ≤ f i+2 ∧ f i ≤ f (i+1)+2 := by
    have h1 := steps (s+i)
    have h2 := steps (t-(i+1))
    rw [show t-(i+1)+1=t-i by unfold t; omega] at h2
    unfold f
    rw [← Nat.add_assoc]
    omega
  have he (i : ℕ) (hi : i ≤ 88) : f i % 2 = c%2 := by
    have h1 := stats s i
    have h2 := stats (t-i) i
    rw [Nat.sub_add_cancel (by unfold t; omega : i ≤ t)] at h2
    unfold f c
    omega
  obtain ⟨⟨a,ha,ha',h1⟩,⟨b,hb,hb',h2⟩⟩ := extremes s t (by unfold t; omega)
  change f a ≤ c at h1
  change c ≤ f b at h2
  have hx : ∃ i, 1 ≤ i ∧ i ≤ 88 ∧ f i = c := by
    rcases le_total a b with hab|hba
    · obtain ⟨i,hi,hi',hf⟩ := intermediate f a b c hab h1 h2
        (fun j _ hj => (hl j (by omega)).1) (fun j _ hj => he j (by omega))
      exact ⟨i,by omega⟩
    · obtain ⟨i,hi,hi',hf⟩ := intermediate (fun j => f (a-j)) 0 (a-b) c (by omega)
        (by simpa using h1) (by rwa [Nat.sub_sub_self hba])
        (fun j _ hj => by
          have hw := (hl (a-(j+1)) (by omega)).2
          rwa [show a-(j+1)+1=a-j by omega] at hw)
        (fun j _ _ => he _ (by omega))
      exact ⟨a-i,by omega⟩
  obtain ⟨i,hi,hi',hf⟩ := hx
  unfold f c t at hf
  rw [Nat.add_sub_assoc (by omega : i ≤ n)] at hf
  have hs := stats s i
  have ht := stats (s+(n-i)) i
  rw [Nat.add_assoc,Nat.sub_add_cancel (by omega : i ≤ n)] at ht
  refine ⟨i,by omega,by omega,?_⟩
  intro a
  fin_cases a <;> norm_num <;> omega
end Border

/- Along every arithmetic progression the slow phase makes every residue accessible. -/
namespace Border

lemma visit (s p a : ℕ) (hp : 0 < p) (ha : a < 14) :
    ∃ j, H (s+j*p) = base (s%2) a := by
  let r := 14*(s+p+1) + (a+14-(s/2)%14)
  have hr : s+p+1 ≤ r := by unfold r; omega
  let D := 28*p
  have hd : 0 < D := by unfold D; omega
  let b := 200*(r*r)/D + 1
  let n := s+b*D
  have hn : 200*(r*r) ≤ n ∧ n+1 < 200*((r+1)*(r+1)) := by
    have ht := Nat.div_add_mod (200*(r*r)) D
    have hm := Nat.mod_lt (200*(r*r)) hd
    have hb : b*D = D*(200*(r*r)/D)+D := by rw [Nat.mul_comm]; unfold b; ring
    have he : (r+1)*(r+1) = r*r+2*r+1 := by ring
    unfold n
    rw [he,hb]
    have hD : D = 28*p := rfl
    omega
  have hphase (t : ℕ) (ht : n ≤ t) (ht' : t ≤ n+1) : phase t = r := by
    unfold phase
    have h1 : r ≤ Nat.sqrt (t/200) := Nat.le_sqrt.mpr (by omega)
    have h2 : Nat.sqrt (t/200) < r+1 := Nat.sqrt_lt.mpr (by omega)
    omega
  have he : n = s+28*(b*p) := by unfold n D; ring
  refine ⟨b*28,?_⟩
  rw [show s+b*28*p = n by rw [he]; ring]
  have h1 := hphase n le_rfl (by omega)
  have h2 := hphase (n+1) (by omega) le_rfl
  have hv : val n = a := by
    rw [val,h1]
    have key : n/2+r = a + 14 * (b*p + s+p+1+1+(s/2)/14) := by
      unfold r
      omega
    rw [key,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  simp [H,h1,h2,hv,show n%2 = s%2 by omega]

lemma nonconstant (s p : ℕ) (hp : 0 < p) (hc : ∀ i, H (s+i*p) = H s) : False := by
  obtain ⟨i,h1⟩ := visit s p 0 hp (by decide)
  obtain ⟨j,h2⟩ := visit s p 3 hp (by decide)
  rw [hc i] at h1
  rw [hc j] at h2
  have hh := h1.symm.trans h2
  rcases (show s%2 = 0 ∨ s%2 = 1 by omega) with h|h <;> rw [h] at hh <;> exact (by decide : ¬_) hh
end Border

/- Equal letter counts force a bounded arithmetic progression of heights to have zero common difference. -/
namespace Border
lemma noPeriod (s p : ℕ) (hp : 0 < p)
    (hc : ∀ i j a, count (s+i*p) p a = count (s+j*p) p a) : False := by
  let f (i : ℕ) := H (s+i*p)
  have step (i : ℕ) : f (i+1) + p = 2*count s p 1 + f i := by
    have ht := (stats (s+i*p) p).1
    rw [hc i 0 1,zero_mul,add_zero] at ht
    unfold f
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact ht.symm
  have hn (i : ℕ) : f i + i*p = i*(2*count s p 1) + H s := by
    induction i with
    | zero => simp [f]
    | succ i ih =>
      rw [Nat.succ_mul,Nat.succ_mul]
      have := step i
      omega
  have ht := hn 4
  have hu : f 4 ≤ 3 := by unfold f; have := bounds (s+4*p); omega
  have hv := bounds s
  have he : p = 2*count s p 1 := by omega
  apply nonconstant s p hp
  intro i
  have hx := hn i
  rw [← he] at hx
  exact Nat.add_right_cancel (hx.trans (Nat.add_comm _ _))

end Border
