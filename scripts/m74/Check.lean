import Compare
open M74
m74 "old" "small" between [2, 5] [3] 3
m74 "checker" "small" between [2, 5] [3] 3
m74 "inputs" "small" between [2, 5] [3] 3
m74 "old" "swapped" between [5, 2] [3] 3
m74 "checker" "swapped" between [5, 2] [3] 3
m74 "inputs" "swapped" between [5, 2] [3] 3
m74 "old" "wrong value" between [2, 5] [3] 4
m74 "inputs" "wrong value" between [2, 5] [3] 4
m74 "old" "unused" unused [2, 50] [3] 3
m74 "checker" "unused" unused [2, 50] [3] 3
m74 "inputs" "unused" unused [2, 1000000000000000000000000000000] [3] 3
m74 "old" "last" last [2] [3, 5] 5
m74 "checker" "last" last [2] [3, 5] 5
m74 "inputs" "last" last [2] [3, 5] 5
m74_show "small" between [2, 5] 3
