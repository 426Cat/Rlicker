# Rlicker
Rlicker is an autoclicker built in rust built to use as little ram as possible without being terminal based.
At the time of writing Rlicker uses ~~1.25~~ (nope now its 1.05 :D ) Megabytes of ram

### It is made for fun it might not work on ur system, my setup: KDE plasma wayland on an Arch based distro.
## This is !!Incompatible!! with Windows and i dont plan on adding windows support

Build instructions:
Download as zip and unzip (or use git) and in the root folder run `cargo build --release` this compiles the binary, the binary is located in /target/release, u can also run `cargo run --release` to both compile and start the binary.
Clicks are injected through a uinput virtual device, the hotkey is read from /dev/input/event*. You need write access to /dev/uinput and read access to /dev/input (`sudo usermod -aG input $USER`) relogin or reboot after command.
